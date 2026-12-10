module

public import SpectralRegularisation.Implementation.VectorProjectionExecutionWork
public import SpectralRegularisation.Implementation.VectorProjectionDotDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionDotLoop
open DeterministicSpectralRegularisation NLAVectorProjectionProgram NLAVectorProjectionExecution
open NLAVectorProjectionDotData

theorem loop_remaining (remaining j count u reference residual : ℕ)
    (initial state : MachineState) (h : Invariant count u reference residual j initial state)
    (hCount : j+remaining=count) :
    ∃ final,execute projectionProgram (22*remaining+1) state=some final ∧
      final.pc=31 ∧ Result count u reference residual initial final := by
  induction remaining generalizing j state with
  | zero =>
    have hj : j=count := by omega
    subst j
    let final : MachineState := {state with pc:=31}
    have he : execute projectionProgram 1 state=some final := by
      exact dotExit_execution state h.pc (by rw [h.count_eq,h.counter])
    refine ⟨final,he,rfl,?_⟩
    exact ⟨⟨h.count_eq,h.u_eq,h.reference_eq,h.residual_eq⟩,h.realPart,h.imagPart,
      h.norm,h.one,h.zeroNat,h.zeroReal,h.memory,h.indices,h.reals⟩
  | succ remaining ih =>
    have hlt : state.indices 86100 < state.indices 86000 := by
      rw [h.counter,h.count_eq]
      omega
    have eg := dotGuard_execution state h.pc hlt
    have er : execute projectionProgram 21 {state with pc:=10}=some (dotRoundState state) :=
      dotRound_execution {state with pc:=10} rfl h.one
    have es := NLAScalarTrialSelector.execute_trans projectionProgram 1 21 state
      {state with pc:=10} (dotRoundState state) eg er
    have hn := round_invariant count u reference residual j initial state h
    obtain ⟨final,he,hp,hd⟩ := ih (j+1) (dotRoundState state) hn (by omega)
    have hall := NLAScalarTrialSelector.execute_trans projectionProgram 22 (22*remaining+1)
      state (dotRoundState state) final es he
    have ht : 22+(22*remaining+1)=22*(remaining+1)+1 := by omega
    rw [ht] at hall
    exact ⟨final,hall,hp,hd⟩

theorem dot_stage (count u reference residual : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Inputs count u reference residual initial) :
    ∃ final,execute projectionProgram (22*count+10) initial=some final ∧
      final.pc=31 ∧ Result count u reference residual initial final := by
  have he := dotSetup_execution initial hp
  have hi := setup_invariant count u reference residual initial h
  obtain ⟨final,hl,hpc,hd⟩ := loop_remaining count 0 count u reference residual
    initial (dotSetupState initial) hi (by omega)
  have hall := NLAScalarTrialSelector.execute_trans projectionProgram 9 (22*count+1)
    initial (dotSetupState initial) final he hl
  have ht : 9+(22*count+1)=22*count+10 := by omega
  rw [ht] at hall
  exact ⟨final,hall,hpc,hd⟩

end NLAVectorProjectionDotLoop
end
