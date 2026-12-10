module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSGuardExecutionWork

@[expose] public section

/-! Actual original-column body: computed projection/residual, real guard,
conditional positive basis update, then unconditional coefficient copyback.
The returned stage records are constructed from every executed kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSBodyExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorGSBodyProgram NLALocalIterationLowNumeratorGSGuardData

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop where
  core : Core original j q final
  stages : ∃ projected chosen : MachineState,
    NLALocalIterationLowNumeratorPrologData.Result original j q initial projected ∧
    Chosen original j q (zeroReady projected) chosen ∧
    NLALocalIterationLowNumeratorCopyBackCalls.Result original j q (original.indices 1)
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientTempStar (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1)) chosen final

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} := by
  refine ⟨h.core.output_pc pc,?_⟩
  rcases h.stages with ⟨p,b,hp,hb,hc⟩
  exact ⟨p,b,hp,hb,⟨hc.toCore.output_pc pc,hc.words,hc.memory,hc.indices,hc.registers⟩⟩

theorem bodyProgram_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hs : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31)
    (hFlags : ∀ k : Fin (original.indices 1),0 <= initial.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)) :
    ∃ ticks final,execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks <= clock (original.indices 0) (original.indices 1) ∧ Result original j q initial final := by
  obtain ⟨tp,p,heP,hhP,htP,hP⟩:=NLALocalIterationLowNumeratorPrologExecution.prologProgram_correct
    original j q initial hp h hj hs hFlags
  let z:=zeroReady p
  obtain ⟨heZ,hhZ⟩:=zero_correct {p with pc:=0} rfl
  obtain ⟨tb,b,heB,hhB,htB,hbCore,hB⟩:=NLALocalIterationLowNumeratorGSGuardExecution.choice_correct
    original j q p hP.toCore hj (current_square hP)
  obtain ⟨tc,c,heC,htC,hC⟩:=NLALocalIterationLowNumeratorCopyBackCalls.coefficientChain_correct original j q b hbCore hj
  have hResult : Result original j q initial c:=⟨hC.toCore,⟨p,b,hP,hB,hC⟩⟩
  have hReset : {initial with pc:=0}=initial:=by rw [←hp]
  let ticks:=tp+1+(1+1+(tb+1+tc))
  have hTrace : ChainExecution sources initial ticks c:=
    .cons _ _ initial p c tp _ (by simpa only [hReset] using heP) hhP
      (.cons _ _ p z c 1 _ heZ hhZ (.cons _ _ z b c tb tc heB hhB heC))
  refine ⟨ticks,{c with pc:=size},chain_executes initial c ticks hp hTrace,
    body_halted _ rfl,?_,result_output_pc hResult size⟩
  let d:=original.indices 0
  let r:=original.indices 1
  change tp <= 101*(d*r)+140*d+74*r+140 at htP
  change tb <= 138*d+179 at htB
  change tc <= 49*r+42 at htC
  dsimp [ticks,clock]
  change tp+1+(1+1+(tb+1+tc)) <= 500*(d+1)*(r+1)
  nlinarith only [htP,htB,htC,Nat.zero_le (d*r),Nat.zero_le d,Nat.zero_le r]

end NLALocalIterationLowNumeratorGSBodyExecution
end
