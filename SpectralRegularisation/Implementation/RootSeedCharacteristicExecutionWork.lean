module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicStagesWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicSemanticWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages
open scoped Matrix.Norms.L2Operator

theorem decoded_difference_norm_congr (n m left right : ℕ) (memLeft memRight : ℕ → ℝ)
    (h : n=m) :
    ‖NLARootSeedKrylovWordBridge.matrixWords n left memLeft-
      NLARootSeedKrylovWordBridge.matrixWords n right memRight‖=
    ‖NLARootSeedKrylovWordBridge.matrixWords m left memLeft-
      NLARootSeedKrylovWordBridge.matrixWords m right memRight‖ :=
  congrArg (fun d : ℕ => ‖NLARootSeedKrylovWordBridge.matrixWords d left memLeft-
    NLARootSeedKrylovWordBridge.matrixWords d right memRight‖) h

theorem characteristicProgram_correct (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hC : 0 < C) (s : MachineState) (hpc : s.pc=0)
    (hL : NLARootSeedBasisMachine.Layout s) (hDelta : 0 < s.registers 89) :
    ∃(ticks : ℕ) (f : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute (characteristicProgram inverseProgram) ticks s=some f ∧
      Halted (characteristicProgram inverseProgram) f ∧
      (ticks:ℝ) ≤ (C+1000)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
      ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory-
        NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  obtain ⟨tb,b,v,m,pairs,hr,ht,hD⟩:=actual_stages inverseProgram q R C hSpec hC s hpc hL hDelta
  have ho:=chain_output inverseProgram hL hD
  have hDelta' : 0 < ({run captureAssignments s with pc:=0}:MachineState).registers 89 :=by
    rw [run_reals]
    exact hDelta
  have hDistance:=ho.seed.perturbation_error hDelta'
  refine ⟨_,finalState inverseProgram s m,pairs,stages_execute hr,stages_halted hr,
    characteristic_clock_bound _ tb C ht,ho,?_⟩
  have hReduced :
      ‖NLARootSeedKrylovWordBridge.matrixWords ((run captureAssignments s).indices 0)
          (s.indices 23) (finalState inverseProgram s m).memory-
        NLARootSeedKrylovWordBridge.matrixWords ((run captureAssignments s).indices 0)
          (s.indices 15) s.memory‖ < s.registers 89/4 :=by
    simpa only [NLARootSeedInitializedMachine.inputMatrix,run_memory,run_reals,
      capture_low s 15 (by decide),capture_low s 23 (by decide)] using hDistance
  have hNorm:=decoded_difference_norm_congr ((run captureAssignments s).indices 0) (s.indices 0)
    (s.indices 23) (s.indices 15) (finalState inverseProgram s m).memory s.memory
    (capture_low s 0 (by decide))
  rw [hNorm] at hReduced
  exact hReduced

theorem exists_characteristic_program :
    ∃(q R : ℕ) (C : ℝ) (program : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀(s : MachineState), s.pc=0 → NLARootSeedBasisMachine.Layout s → 0 < s.registers 89 →
      ∃(ticks : ℕ) (f : MachineState)
        (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
        execute program ticks s=some f ∧ Halted program f ∧
        (ticks:ℝ) ≤ C*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
        ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory-
          NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+1000,characteristicProgram p,hq,hR,by linarith,?_⟩
  intro s hpc hL hDelta
  exact characteristicProgram_correct p q R C hStandalone hC s hpc hL hDelta

end NLARootSeedCharacteristicMachine
end
