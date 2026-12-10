module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDecodedWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateBridgeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLARootSeedKrylovWordBridge NLARootSeedKrylov NLARootSeedCoefficientMatrix
open NLARootSeedCoefficientMatrixMachine
open scoped Matrix.Norms.L2Operator

def CoefficientMeaning (n H P product inverse : ℕ) (memory : ℕ → ℝ) : Prop :=
  (∀ j, j ≤ n → readComplex memory P j=(matrixWords n H memory).charpoly.coeff j) ∧
    IsUnit (krylovMatrix (matrixWords n H memory)) ∧
    matrixWords n product memory=candidateCoefficientMatrix (matrixWords n H memory) ∧
    matrixWords n inverse memory=(candidateCoefficientMatrix (matrixWords n H memory))⁻¹

structure CoefficientData (s : MachineState) : Prop where
  dimension : 2 ≤ s.indices 0
  h_end : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 31
  polynomial_end : s.indices 26+2*(s.indices 0+1) ≤ s.indices 31
  product_end : s.indices 29+2*(s.indices 0*s.indices 0) ≤ s.indices 31
  inverse_end : s.indices 30+2*(s.indices 0*s.indices 0) ≤ s.indices 31
  meaning : CoefficientMeaning (s.indices 0) (s.indices 16) (s.indices 26) (s.indices 29)
    (s.indices 30) s.memory

theorem CoefficientMeaning.memory_transfer {n H P product inverse : ℕ} {before after : ℕ → ℝ}
    (h : CoefficientMeaning n H P product inverse before)
    (hH : matrixWords n H after=matrixWords n H before)
    (hP : ∀ j, j ≤ n → readComplex after P j=readComplex before P j)
    (hProduct : matrixWords n product after=matrixWords n product before)
    (hInverse : matrixWords n inverse after=matrixWords n inverse before) :
    CoefficientMeaning n H P product inverse after := by
  rcases h with ⟨hCoeff,hUnit,hProd,hInv⟩
  unfold CoefficientMeaning
  rw [hH,hProduct,hInverse]
  exact ⟨fun j hj => (hP j hj).trans (hCoeff j hj),hUnit,hProd,hInv⟩

theorem coefficientAllocated_product_end {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f) :
    f.indices 29+2*(f.indices 0*f.indices 0) ≤ f.indices 31 := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  rw [hC.product,hC.count,hC.frontier]
  have hh := inverse_output_before_frontier q R {mid with pc:=0}
  have ht := product_before_inverse q R {mid with pc:=0}
  omega

theorem coefficientAllocated_meaning {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) :
    CoefficientMeaning (f.indices 0) (f.indices 16) (f.indices 26) (f.indices 29) (f.indices 30) f.memory := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  let H := matrixWords (mid.indices 0) (mid.indices 16) mid.memory
  have hP := characteristic_coefficients_decoded hMid.characteristic
  have hK := characteristic_krylov_decoded hMid.characteristic
  have hUnit := characteristic_krylov_unit hMid.characteristic
  have hInputs := allocated_coefficient_inputs hMid hq hn
  have hHBefore := characteristic_hbase_before_reverse hMid.characteristic
    (NLARootSeedAllocatedMachine.allocator_layout s hn)
  have hHMem := hC.matrix_preserved (mid.indices 0) (mid.indices 16) hHBefore
  rw [hC.count,hC.hbase,hC.pbase,hC.product,hC.inverse]
  unfold CoefficientMeaning
  rw [hHMem]
  refine ⟨?_,hUnit,hC.product_meaning H hP hK,hC.inverse_meaning H hP hK hUnit⟩
  intro j hj
  change j ≤ mid.indices 0 at hj
  have hpEnd := hInputs.1.polynomial_end
  have ha0 : mid.indices 26+2*j < NLARootSeedCoefficientMatrixMachine.reverseBase q R mid := by omega
  have ha1 : mid.indices 26+2*j+1 < NLARootSeedCoefficientMatrixMachine.reverseBase q R mid := by omega
  have hWord : readComplex f.memory (mid.indices 26) j=readComplex mid.memory (mid.indices 26) j := by
    simp only [readComplex,hC.data.outside _ (Or.inl ha0),hC.data.outside _ (Or.inl ha1)]
  exact hWord.trans (hP j hj)

theorem coefficientAllocated_data {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) : CoefficientData f := by
  have hL := coefficientAllocated_layout h hq hn
  exact ⟨hL.dimension,hL.h_end,hL.polynomial_end,coefficientAllocated_product_end h,
    hL.inverse_end,coefficientAllocated_meaning h hq hn⟩

theorem CoefficientData.prefix_transfer {s f : MachineState} (h : CoefficientData s)
    (h0 : f.indices 0=s.indices 0) (h16 : f.indices 16=s.indices 16)
    (h26 : f.indices 26=s.indices 26) (h29 : f.indices 29=s.indices 29)
    (h30 : f.indices 30=s.indices 30) (h31 : s.indices 31 ≤ f.indices 31)
    (hm : ∀ addr, addr < s.indices 31 → f.memory addr=s.memory addr) : CoefficientData f := by
  constructor
  · simpa only [h0] using h.dimension
  · rw [h0,h16]
    exact h.h_end.trans h31
  · rw [h0,h26]
    exact h.polynomial_end.trans h31
  · rw [h0,h29]
    exact h.product_end.trans h31
  · rw [h0,h30]
    exact h.inverse_end.trans h31
  · rw [h0,h16,h26,h29,h30]
    apply h.meaning.memory_transfer
    · exact NLARootSeedInverseMachine.matrix_below _ _ _ s f h.h_end hm
    · intro j hj
      have hEnd := h.polynomial_end
      have ha0 : s.indices 26+2*j < s.indices 31 := by omega
      have ha1 : s.indices 26+2*j+1 < s.indices 31 := by omega
      simp only [readComplex,hm _ ha0,hm _ ha1]
    · exact NLARootSeedInverseMachine.matrix_below _ _ _ s f h.product_end hm
    · exact NLARootSeedInverseMachine.matrix_below _ _ _ s f h.inverse_end hm

theorem coefficientAllocatedProgram_with_data
    (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hq : 2 ≤ q) (hC : 0 < C) (s : MachineState) (hp : s.pc=0)
    (hn : 2 ≤ s.indices 0) (hDelta : 0 < s.registers 89) :
    ∃ ticks f, execute (NLARootSeedCoefficientAllocatedMachine.coefficientAllocatedProgram q R inverseProgram)
        ticks s=some f ∧
      Halted (NLARootSeedCoefficientAllocatedMachine.coefficientAllocatedProgram q R inverseProgram) f ∧
      (ticks:ℝ) ≤ (2*C+1700)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧
      NLARootSeedCoefficientAllocatedMachine.Output q R s f ∧ CoefficientData f ∧
      ‖matrixWords (s.indices 0) (f.indices 23) f.memory-
        NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 := by
  obtain ⟨ticks,f,he,hh,ht,ho,hDist⟩ :=
    NLARootSeedCoefficientAllocatedMachine.coefficientAllocatedProgram_correct
      inverseProgram q R C hSpec hq hC s hp hn hDelta
  exact ⟨ticks,f,he,hh,ht,ho,coefficientAllocated_data ho hq hn,hDist⟩

end NLARootSeedRowUpdateMachine
end
