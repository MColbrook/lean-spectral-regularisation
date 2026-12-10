module

public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseWork

@[expose] public section

/-! Weighted scalar and budget publication. The frame proofs generalize RootFirstIndividualPhaseOutputWork.
The live frontier returns to its old value. The peak frame still records
all actual scratch writes,which are dead once selection has returned. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPhase
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootFirstIndividualPhase NLARootLocalStagePotential

variable {backend : UniformBackend} {n t F Ab A j : ℕ} {pPoly qPoly : Polynomial ℂ}
  {r : ℝ} {c : ℂ} {initial kernel : MachineState} {z : ℂ}

theorem weighted_kernel_cache (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z)
    (i : ℕ) (hi : 127000 ≤ i) : kernel.indices i=(prepared initial).indices i :=
  h.indices i (by omega)

theorem weighted_returned_values (hn : initial.indices 0=n)
    (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z) :
    (returned kernel).indices 0=n ∧ (returned kernel).indices 1=initial.indices 1 ∧
    (returned kernel).indices 2=initial.indices 2 ∧
    (returned kernel).indices 4500=initial.indices 4500 ∧
    (returned kernel).indices 127150=j ∧ (returned kernel).indices 127151=Ab := by
  have hc:=weighted_kernel_cache h
  have hv:=prepared_values initial
  have hz : kernel.indices 127090=0 := (hc _ (by decide)).trans hv.1
  obtain ⟨hJ,hAb,h0,h1,h2,hB⟩:=finished_values kernel hz
  exact ⟨h0.trans ((hc _ (by decide)).trans (hv.2.1.trans hn)),
    h1.trans ((hc _ (by decide)).trans hv.2.2.1),
    h2.trans ((hc _ (by decide)).trans hv.2.2.2.1),
    hB.trans ((hc _ (by decide)).trans hv.2.2.2.2.1),
    hJ.trans h.selected_index.1,hAb.trans h.budget_word⟩

theorem weighted_returned_metadata (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) : (returned kernel).indices i=initial.indices i := by
  have hz : kernel.indices 127090=0 :=
    (weighted_kernel_cache h 127090 (by decide)).trans (prepared_values initial).1
  have he:=finished_metadata kernel i hi hj hz
  have hc:=weighted_kernel_cache h (127115+(i-15)) (by omega)
  have hs:=prepared_metadata initial (i-15) (by omega)
  have hIndex : 15+(i-15)=i := by omega
  rw [hIndex] at hs
  exact he.trans (hc.trans hs)

theorem weighted_returned_indices (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z)
    (i : ℕ) (hi : 90000 ≤ i) (hout : i < 127000 ∨ 127200 ≤ i) :
    (returned kernel).indices i=initial.indices i :=
  (finished_frame kernel i hi (by omega)).trans
    ((h.indices i (by omega)).trans (prepared_frame initial i (by omega) (by omega) hout))

theorem weighted_returned_reals (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z)
    (i : ℕ) (hi : 73 ≤ i) (hout : i < 127000 ∨ 127200 ≤ i) :
    (returned kernel).registers i=initial.registers i :=
  (realFinished_frame {finished kernel with pc:=0} i (by omega) (by omega) (by omega) (by omega)).trans
    ((congrFun (finished_reals kernel) i).trans
      ((h.reals i hi).trans
        ((realPrepared_frame {prepared initial with pc:=0} i (by omega) (by omega) (by omega)).trans
          (congrFun (prepared_reals initial) i))))

theorem weighted_returned_memory (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z)
    (a : ℕ) (ha : a < initial.indices 31 ∨ peak n F A ≤ a) :
    (returned kernel).memory a=initial.memory a :=
  (congrFun (returned_memory_eq kernel) a).trans (h.memory a ha)

theorem weighted_returned_coefficient (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z) :
    NLAExponentialWeightCoefficientProgram.coefficientInput (returned kernel)=
      NLAExponentialWeightCoefficientProgram.coefficientInput initial := by
  have h20 : kernel.registers 127020=initial.registers 20 :=
    (h.reals 127020 (by decide)).trans
      ((realPrepared_values {prepared initial with pc:=0}).2.1.trans (congrFun (prepared_reals initial) 20))
  have h21 : kernel.registers 127021=initial.registers 21 :=
    (h.reals 127021 (by decide)).trans
      ((realPrepared_values {prepared initial with pc:=0}).2.2.trans (congrFun (prepared_reals initial) 21))
  have hf:=realFinished_values {finished kernel with pc:=0}
  apply Complex.ext
  · exact hf.2.2.1.trans ((congrFun (finished_reals kernel) 127020).trans h20)
  · exact hf.2.2.2.trans ((congrFun (finished_reals kernel) 127021).trans h21)

theorem weighted_returned_scalar (h : WeightedKernel backend n pPoly qPoly r c initial kernel t F Ab A j z) :
    (⟨(returned kernel).registers 127040,(returned kernel).registers 127041⟩:ℂ)=(r:ℂ)*z := by
  apply Eq.trans _ h.scalar
  have hf:=realFinished_values {finished kernel with pc:=0}
  apply Complex.ext
  · exact hf.1.trans (congrFun (finished_reals kernel) 4)
  · exact hf.2.1.trans (congrFun (finished_reals kernel) 5)

theorem phase_choice (p : Parameters) (B E F0 F1 : CMatrix p.n) (q : Polynomial ℂ)
    {k u Ab A j : ℕ} {a b : MachineState} {z : ℂ}
    (h : WeightedKernel backend p.n B.charpoly q p.radius (coefficient p E F0) a b k u Ab A j z)
    (close : ‖NLAExponentialWeightCoefficientProgram.coefficientInput a-coefficient p E F0‖≤1/100)
    (pencil : ∀ t : ℂ,(B+t • F1).charpoly=B.charpoly-Polynomial.C t*q) :
    PhaseChoice p ⟨B,E⟩ F1 F0 Ab (NLAExponentialWeightCoefficientProgram.coefficientInput a) z := by
  refine ⟨close,h.budgets.2.1,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h.radial
  · intro w hw
    have weighted:=h.weighted w hw
    rw [h.scalar,←pencil ((p.radius:ℂ)*w),←pencil ((p.radius:ℂ)*z)] at weighted
    exact weighted

end NLARootRecurrentPhase
end
