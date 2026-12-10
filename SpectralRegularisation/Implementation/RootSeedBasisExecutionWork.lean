module

public import SpectralRegularisation.Implementation.RootSeedBasisStagesWork
public import SpectralRegularisation.Implementation.RootSeedBasisErrorWork
public import SpectralRegularisation.Implementation.RootSeedBasisClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLARootSeedStages
open scoped Matrix.Norms.L2Operator

theorem basisProgram_correct (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hC : 0 < C) (s : MachineState) (hpc : s.pc=0) (hL : Layout s)
    (hDelta : 0 < s.registers 89) :
    ∃(ticks : ℕ) (f : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute (basisProgram inverseProgram) ticks s=some f ∧
      Halted (basisProgram inverseProgram) f ∧
      (ticks:ℝ) ≤ (C+900)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
      ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory-
        NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  obtain ⟨ti,tc,tinv,i,j,l,r,pairs,hr,htI,htC,htInv,hD⟩:=
    actual_stages inverseProgram q R C hSpec s hpc hL hDelta
  have ho:=chain_output inverseProgram hL hD
  refine ⟨_,finalState inverseProgram s r,pairs,stages_execute hr,stages_halted hr,
    basis_clock_bound _ ti tc tinv C hC htI htC htInv,ho,ho.perturbation_error hDelta⟩

theorem exists_basis_program :
    ∃(q R : ℕ) (C : ℝ) (program : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀(s : MachineState), s.pc=0 → Layout s → 0 < s.registers 89 →
      ∃(ticks : ℕ) (f : MachineState)
        (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
        execute program ticks s=some f ∧ Halted program f ∧
        (ticks:ℝ) ≤ C*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
        ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory-
          NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+900,basisProgram p,hq,hR,by linarith,?_⟩
  intro s hpc hL hDelta
  exact basisProgram_correct p q R C hStandalone hC s hpc hL hDelta

end NLARootSeedBasisMachine
end
