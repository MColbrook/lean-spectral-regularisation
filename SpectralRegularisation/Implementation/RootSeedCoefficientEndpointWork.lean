module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateExecutionWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateSemanticWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovWordBridge
open scoped Matrix.Norms.L2Operator

theorem CoefficientData.layout {s : MachineState} (h : CoefficientData s) : Layout s :=
  ⟨h.dimension,h.h_end,h.polynomial_end,h.inverse_end⟩

theorem exists_coefficient_data_program :
    ∃ (q R : ℕ) (C : ℝ) (code : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀ s : MachineState, s.pc=0 → 2 ≤ s.indices 0 → 0 < s.registers 89 →
        ∃ ticks f, execute code ticks s=some f ∧ Halted code f ∧
          (ticks:ℝ) ≤ C*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧
          NLARootSeedCoefficientAllocatedMachine.Output q R s f ∧ CoefficientData f ∧
          ‖matrixWords (s.indices 0) (f.indices 23) f.memory-
            NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 := by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩ :=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,2*C+1700,NLARootSeedCoefficientAllocatedMachine.coefficientAllocatedProgram q R p,
    hq,hR,by linarith,?_⟩
  intro s hp hn hDelta
  exact coefficientAllocatedProgram_with_data p q R C hStandalone hq hC s hp hn hDelta

theorem Output.coefficient_data {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) : CoefficientData final := by
  apply hData.prefix_transfer
  · exact h.low 0 (by left; rfl)
  · exact h.low 16 (by right; omega)
  · exact h.low 26 (by right; omega)
  · exact h.low 29 (by right; omega)
  · exact h.low 30 (by right; omega)
  · exact (h.low 31 (by right; omega)).symm.le
  · intro addr ha
    apply h.data.outside addr
    left
    unfold differenceBase
    omega

theorem rowUpdateProgram_charpoly (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hMonic : target.Monic) (hDegree : target.natDegree=initial.indices 0) :
    ∃ ticks final, execute rowUpdateProgram ticks initial=some final ∧ Halted rowUpdateProgram final ∧
      ticks ≤ 500*(initial.indices 0+1)^2 ∧ Output initial final ∧ CoefficientData final ∧
      (matrixWords (initial.indices 0) (final.indices 34) final.memory).charpoly=target := by
  obtain ⟨ticks,final,he,hh,ht,ho⟩ := rowUpdateProgram_correct initial hp hData.layout
  refine ⟨ticks,final,he,hh,ht,ho,ho.coefficient_data hData,?_⟩
  exact ho.charpoly_meaning _ target (by have hh := hData.dimension; omega) rfl
    (fun j hj => hData.meaning.1 j (Nat.le_of_lt hj))
    (fun j hj => hF j (Nat.le_of_lt hj))
    hData.meaning.2.2.2 hData.meaning.2.1 hMonic hDegree

end NLARootSeedRowUpdateMachine
end
