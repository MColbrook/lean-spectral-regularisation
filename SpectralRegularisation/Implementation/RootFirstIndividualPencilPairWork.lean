module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilConjugateWork

@[expose] public section

/-! Width zero is supplied literally to the existing actual FFT-backed
characteristic pair producer. Empty generator arrays require no words.
All nonempty spans and the node norm are caller-derived internal facts. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem Conjugated.read_before {n : ℕ} {initial final : MachineState}
    (h : Conjugated n initial final) (base count k : ℕ)
    (hs : base+2*count ≤ initial.indices 31) (hk : k < count) :
    NLAPolynomialDegree.readComplex final.memory base k=NLAPolynomialDegree.readComplex initial.memory base k := by
  apply Complex.ext
  · exact h.memory _ (Or.inl (by omega))
  · exact h.memory _ (Or.inl (by omega))

theorem pair_execution (n : ℕ) (initial conjugated : MachineState)
    (hn : initial.indices 0=n) (hc : Conjugated n initial conjugated)
    (hl : initial.indices 120004+2*n ≤ initial.indices 31)
    (hx : initial.indices 110012+2*n ≤ initial.indices 31)
    (hy : initial.indices 110013+2*n ≤ initial.indices 31)
    (hnorm : ∀ i : ℕ,i < n → ‖NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i‖ ≤ 2) :
    ∃ ticks final,NLAFFTClientReferenceCauchyPencilPairRoot.Output 32 n 0
      (initial.indices 120004) (arena n (initial.indices 31)) (arena n (initial.indices 31))
      (arena n (initial.indices 31)) (initial.indices 110012) (initial.indices 110013)
      (arena n (initial.indices 31)) ticks {paired conjugated with pc:=0} final := by
  have hv:=prepared_values initial
  have hz : conjugated.indices 126090=0 :=
    (hc.cache 126090 (by decide) (by decide)).trans hv.1
  have hN : conjugated.indices 126000=n :=
    (hc.cache 126000 (by decide) (by decide)).trans (hv.2.1.trans hn)
  have hY : conjugated.indices 110013=initial.indices 110013 :=
    hc.indices _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have hArena : conjugated.indices 126022=arena n (initial.indices 31) := by
    exact (hc.cache 126022 (by decide) (by decide)).trans
      (hv.2.2.2.2.2.2.2.2.1.trans (congrArg (fun q=>arena q (initial.indices 31)) hn))
  have hL : conjugated.indices 120004=initial.indices 120004 :=
    hc.indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have hX : conjugated.indices 110012=initial.indices 110012 :=
    hc.indices _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩:=paired_values conjugated hz
  have hNorm : ∀ i : ℕ,i < n →
      ‖NLAPolynomialDegree.readComplex ({paired conjugated with pc:=0}:MachineState).memory (initial.indices 120004) i‖ ≤ 2 := by
    intro i hi
    change ‖NLAPolynomialDegree.readComplex (paired conjugated).memory (initial.indices 120004) i‖ ≤ 2
    rw [paired_memory,hc.read_before (initial.indices 120004) n i hl hi]
    exact hnorm i hi
  exact NLAFFTClientReferenceCauchyPencilPairRoot.pencilProgram_correct 32 n 0
    (initial.indices 120004) (arena n (initial.indices 31)) (arena n (initial.indices 31))
    (arena n (initial.indices 31)) (initial.indices 110012) (initial.indices 110013)
    (arena n (initial.indices 31)) (by decide) {paired conjugated with pc:=0} rfl
    (a0.trans hN) a1 (a2.trans hL) (a3.trans hArena) (a4.trans hArena) (a5.trans hArena)
    (a6.trans hX) (a7.trans hY) (a8.trans hArena)
    (by unfold arena;omega) (by simp) (by simp) (by simp)
    (by unfold arena;omega) (by unfold arena;omega) hNorm

end NLARootFirstIndividualPencil
end
