module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPositiveExecutionWork

@[expose] public section

/-! Actual real-flag choice and complete scan body. The current flag is
physically read and tested. No sign, nonzero or selected-count premise is
needed by the executable scan. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionBodyExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorCompactionProgram NLALocalIterationLowNumeratorCompactionData
open NLALocalIterationLowNumeratorCompactionSetup

def choiceSize : ℕ := NLALocalIterationLowNumeratorRealChoice.size positiveProgram skipProgram

def Chosen (original : MachineState) (j q q' : ℕ) (initial final : MachineState) : Prop :=
  (q'=q ∧ ¬0 < initial.registers 64 ∧ final.memory=initial.memory ∧ final.indices=initial.indices ∧ final.registers=initial.registers) ∨
  (q'=q+1 ∧ 0 < initial.registers 64 ∧
    NLALocalIterationLowNumeratorCompactionPositiveExecution.Result original j q initial final)

theorem chosen_output_pc {original initial final : MachineState} {j q q' : ℕ}
    (h : Chosen original j q q' initial final) (pc : ℕ) :
    Chosen original j q q' initial {final with pc:=pc} := by
  rcases h with h|⟨hq,hp,hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨hq,hp,NLALocalIterationLowNumeratorCompactionPositiveExecution.result_output_pc hr pc⟩

theorem choice_correct (original initial : MachineState) (j q : ℕ) (hp : initial.pc=0)
    (h : Cache original j q initial) (hj : j < original.indices 1) (hz : initial.registers 82=0) :
    ∃ ticks final q',execute choiceProgram ticks initial=some final ∧ Halted choiceProgram final ∧
      ticks <= positiveClock (original.indices 0) (original.indices 1)+2 ∧
      Cache original j q' final ∧ Chosen original j q q' initial final := by
  by_cases hPos : 0 < initial.registers 64
  · obtain ⟨tn,n,heN,hhN,htN,hN⟩:=NLALocalIterationLowNumeratorCompactionPositiveExecution.positiveProgram_correct
      original initial j q hp h hj
    have hReset : {initial with pc:=0}=initial:=by rw [←hp]
    have he:=NLALocalIterationLowNumeratorRealChoice.execute_true 82 64 positiveProgram skipProgram
      initial n hp (by rw [hz];exact hPos) tn (by simpa only [hReset] using heN) hhN
    have hOut:=NLALocalIterationLowNumeratorCompactionPositiveExecution.result_output_pc hN choiceSize
    refine ⟨tn+2,{n with pc:=choiceSize},q+1,?_,?_,by omega,hOut.cache,Or.inr ⟨rfl,hPos,hOut⟩⟩
    · exact he
    · exact NLALocalIterationLowNumeratorRealChoice.code_halted 82 64 _ _ _ rfl
  · have heSkip : execute skipProgram 0 {initial with pc:=0}=some {initial with pc:=0}:=rfl
    have hhSkip : Halted skipProgram {initial with pc:=0}:=rfl
    have he:=NLALocalIterationLowNumeratorRealChoice.execute_false 82 64 positiveProgram skipProgram
      initial {initial with pc:=0} hp (by rw [hz];exact hPos) 0 heSkip hhSkip
    have hOut : Cache original j q {initial with pc:=choiceSize}:=by exact {h with toCore:=h.toCore.output_pc choiceSize}
    refine ⟨2,{initial with pc:=choiceSize},q,?_,?_,by dsimp [positiveClock];omega,hOut,Or.inl ⟨rfl,hPos,rfl,rfl,rfl⟩⟩
    · exact he
    · exact NLALocalIterationLowNumeratorRealChoice.code_halted 82 64 _ _ _ rfl

structure Result (original : MachineState) (j q q' : ℕ) (initial final : MachineState) : Prop where
  cache : Cache original j q' final
  chosen : Chosen original j q q' {setupReady original j initial with pc:=0} final

theorem result_output_pc {original initial final : MachineState} {j q q' : ℕ}
    (h : Result original j q q' initial final) (pc : ℕ) : Result original j q q' initial {final with pc:=pc} :=
  ⟨by exact {h.cache with toCore:=h.cache.toCore.output_pc pc},chosen_output_pc h.chosen pc⟩

theorem bodyProgram_correct (original initial : MachineState) (j q : ℕ) (hp : initial.pc=0)
    (h : Cache original j q initial) (hj : j < original.indices 1) :
    ∃ ticks final q',execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks <= bodyClock (original.indices 0) (original.indices 1) ∧ Result original j q q' initial final := by
  let a:=setupReady original j initial
  obtain ⟨heA,hhA⟩:=setup_correct hp h
  have ha : Cache original j q {a with pc:=0}:=by
    have hh:=setup_cache h
    exact {hh with toCore:=hh.toCore.output_pc 0}
  obtain ⟨tc,c,q',heC,hhC,htC,hc,hChosen⟩:=choice_correct original {a with pc:=0} j q rfl ha hj
    (setup_values original j initial).2
  have hReset : {initial with pc:=0}=initial:=by rw [←hp]
  let ticks:=3+1+(tc+1+0)
  have hTrace : ChainExecution bodySources initial ticks c:=
    .cons _ _ initial a c 3 _ (by simpa only [hReset] using heA) hhA
      (.cons _ [] a c c tc 0 heC hhC (.nil c))
  have hResult : Result original j q q' initial c:=⟨hc,hChosen⟩
  refine ⟨ticks,{c with pc:=bodySize},q',body_chain_executes initial c ticks hp hTrace,
    body_halted _ rfl,?_,result_output_pc hResult bodySize⟩
  dsimp [ticks,bodyClock,positiveClock] at *
  omega

end NLALocalIterationLowNumeratorCompactionBodyExecution
end
