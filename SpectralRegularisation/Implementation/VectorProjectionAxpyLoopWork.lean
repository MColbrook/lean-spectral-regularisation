module

public import SpectralRegularisation.Implementation.VectorProjectionExecutionWork
public import SpectralRegularisation.Implementation.VectorProjectionAxpyDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionAxpyLoop
open DeterministicSpectralRegularisation
open NLAVectorProjectionProgram NLAVectorProjectionExecution NLAVectorProjectionMath
open NLAVectorProjectionDotData NLAVectorSquaredSumProgram

structure Result (count u reference residual : ℕ) (initial final : MachineState) : Prop
    extends Inputs count u reference residual final where
  realPart : final.registers 90=(coefficient count u reference initial.memory).re
  imagPart : final.registers 91=(coefficient count u reference initial.memory).im
  norm : final.registers 92=value count 1 u initial.memory
  memory : final.memory=memoryBlockWrite initial.memory residual (2*count)
    (outputWord u residual initial.memory (coefficient count u reference initial.memory))
  indices : ∀ k,k<86100 ∨ 86106 ≤ k → final.indices k=initial.indices k
  reals : ∀ k,k<90 ∨ 105 ≤ k → final.registers k=initial.registers k

theorem loop_remaining (remaining j count u reference residual : ℕ)
    (initial state : MachineState)
    (h : NLAVectorProjectionAxpyData.Invariant count u reference residual j initial state)
    (hCount : j+remaining=count)
    (hSeparate : u+2*count ≤ residual ∨ residual+2*count ≤ u) :
    ∃ final,execute projectionProgram (22*remaining+1) state=some final ∧
      final.pc=62 ∧ Result count u reference residual initial final := by
  induction remaining generalizing j state with
  | zero =>
    have hj : j=count := by omega
    subst j
    let final : MachineState := {state with pc:=62}
    have he : execute projectionProgram 1 state=some final :=
      axpyExit_execution state h.pc (by rw [h.count_eq,h.counter])
    refine ⟨final,he,rfl,?_⟩
    exact ⟨⟨h.count_eq,h.u_eq,h.reference_eq,h.residual_eq⟩,h.realPart,h.imagPart,
      h.norm,h.memory,h.indices,h.reals⟩
  | succ remaining ih =>
    have hj : j<count := by omega
    have hlt : state.indices 86100 < state.indices 86000 := by
      rw [h.counter,h.count_eq]
      exact hj
    have eg := axpyGuard_execution state h.pc hlt
    have er : execute projectionProgram 21 {state with pc:=41}=some (axpyRoundState state) :=
      axpyRound_execution {state with pc:=41} rfl h.one
    have es := NLAScalarTrialSelector.execute_trans projectionProgram 1 21 state
      {state with pc:=41} (axpyRoundState state) eg er
    have hn := NLAVectorProjectionAxpyData.round_invariant count u reference residual j
      initial state h hj hSeparate
    obtain ⟨final,he,hp,hd⟩ := ih (j+1) (axpyRoundState state) hn (by omega)
    have hall := NLAScalarTrialSelector.execute_trans projectionProgram 22 (22*remaining+1)
      state (axpyRoundState state) final es he
    have ht : 22+(22*remaining+1)=22*(remaining+1)+1 := by omega
    rw [ht] at hall
    exact ⟨final,hall,hp,hd⟩

end NLAVectorProjectionAxpyLoop
end
