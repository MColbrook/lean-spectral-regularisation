module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRankWork

@[expose] public section

/-! Exact active-column compaction algebra, reusing Mathlib finite-image
sum transport and the checked finite rank identity. The runtime scan must
construct its embedding, coverage of nonzero columns and copied factors. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionMath
open NLALocalIterationLowNumeratorFactorization
open scoped BigOperators

def compactBasis {d r q : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (f : Fin q → Fin r) : Matrix (Fin d) (Fin q) ℂ :=
  fun i t=>U i (f t)

def compactCoefficients {r q : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (f : Fin q → Fin r) : Matrix (Fin q) (Fin r) ℂ :=
  fun t j=>H (f t) j

theorem compact_mul {d r q : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin q → Fin r) (hInj : Function.Injective f)
    (hOmitted : ∀ k : Fin r,(∀ t : Fin q,f t≠k) → ∀ i : Fin d,U i k=0) :
    (compactBasis U f*compactCoefficients H f)=U*H := by
  classical
  funext i j
  simp only [Matrix.mul_apply,compactBasis,compactCoefficients]
  have hImage : (∑ k∈Finset.univ.image f,U i k*H k j)=∑ t : Fin q,U i (f t)*H (f t) j :=
    Finset.sum_image hInj.injOn
  rw [←hImage]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k hk hNot
  have hNone : ∀ t : Fin q,f t≠k := by
    intro t ht
    exact hNot (Finset.mem_image.mpr ⟨t,Finset.mem_univ t,ht⟩)
  rw [hOmitted k hNone i,zero_mul]

theorem compact_square {d r q : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (f : Fin q → Fin r) (k : Fin q) :
    columnSquare (fun i t=>U i (f t)) k=columnSquare U (f k) := rfl

theorem compact_pairing {d r q : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (f : Fin q → Fin r) (j k : Fin q) :
    columnPairing (fun i t=>U i (f t)) j k=columnPairing U (f j) (f k) := rfl

theorem compact_rank {d r q : ℕ} (A U : Matrix (Fin d) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin q → Fin r) (hInj : Function.Injective f)
    (hOmitted : ∀ k : Fin r,(∀ t : Fin q,f t≠k) → ∀ i : Fin d,U i k=0)
    (hFactor : A=U*H) (hSpan : ∀ k : Fin r,(fun i=>U i k)∈columnSpace A)
    (hOrthogonal : ∀ j k : Fin r,j≠k → columnPairing U j k=0)
    (hPositive : ∀ t : Fin q,0 < columnSquare U (f t)) : columnRank A=q ∧ q <= min d r := by
  have hF : A=(compactBasis U f*compactCoefficients H f):=
    hFactor.trans (compact_mul U H f hInj hOmitted).symm
  have hRank : columnRank A=q:=columnRank_eq_of_factor A (fun i t=>U i (f t)) (fun t j=>H (f t) j) hF
    (fun t=>hSpan (f t)) (fun j k hjk=>hOrthogonal (f j) (f k) (fun hh=>hjk (hInj hh))) hPositive
  exact ⟨hRank,by rw [←hRank];exact columnRank_le A⟩

end NLALocalIterationLowNumeratorCompactionMath
end
