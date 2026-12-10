module

public import SpectralRegularisation.Implementation.RootInitialCandidateExecutionWork
public import SpectralRegularisation.Implementation.RootInitialCandidateNonzeroWork

@[expose] public section

/-! Physical rank-one candidate algebra. The actual selected scalar
adjugates equal one even when the small matrix is singular. Reuse the
checked stored-Cauchy entry identities and manuscript resolvent-vector
definitions; no nonzero, selected-cofactor or exact-root oracle is added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateAlgebra
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAFFTClientResolventQueryCofactorMeaning NLASelectedCofactorBatchMeaning
  NLAFFTClientStoredCandidateAlgebra NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLAResolventVectorAlgebra

theorem selected_value_rank_one (column : Bool) (M : CMatrix 1)
    (row col i : Fin 1) : selectedValue column M.adjugate row col i=1 := by
  have hr : row=0 := Subsingleton.elim _ _
  have hc : col=0 := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  subst row
  subst col
  subst i
  rw [Matrix.adjugate_fin_one]
  cases column <;> simp [selectedValue]

theorem selected_vectors_rank_one (column : Bool)
    (n p count queries lambda K L R node output : ℕ) (original memory : ℕ→ℝ)
    (h : SelectedVectors column n 1 p count queries lambda K L R node output original memory) :
    ∀ i : Fin 1,NLAPolynomialDegree.readComplex memory output (selectedIndex column count 1 node i.val)=1 := by
  obtain ⟨row,col,hmax,hfirst,hwords⟩:=h (by decide)
  intro i
  exact (hwords i).trans (selected_value_rank_one column _ row col i)

theorem right_candidate_source {n : ℕ} (D : SourceData n 1 1)
    (z : Fin n→ℂ) (C : Matrix (Fin 1) (Fin n) ℂ)
    (hC : ∀ j,C 0 j=1) (i j : Fin n) :
    rightCandidate D.eigenvals z D.Q C D.X₀ i j=sourceRight D (z j) 0 i 0 := by
  have hColumn : columnAt C j=adjugateColumn (rightSmall D.eigenvals (z j) D.Q D.F D.S) 0 := by
    ext a b
    have ha : a=0 := Subsingleton.elim _ _
    subst a
    simpa only [columnAt,adjugateColumn,Matrix.adjugate_fin_one,Matrix.one_apply_eq] using hC j
  rw [right_candidate_entry,hColumn]
  rfl

theorem left_candidate_source {n : ℕ} (D : SourceData n 1 1)
    (z : Fin n→ℂ) (U : Matrix (Fin n) (Fin 1) ℂ)
    (hU : ∀ i,U i 0=1) (i j : Fin n) :
    leftCandidate D.eigenvals z U D.Sᴴ D.W₀ i j=sourceLeft D (z i) 0 0 j := by
  have hRow : rowAt U i=adjugateRow (leftSmall D.eigenvals (z i) D.Q D.F D.S) 0 := by
    ext a b
    have hb : b=0 := Subsingleton.elim _ _
    subst b
    simpa only [rowAt,adjugateRow,Matrix.adjugate_fin_one,Matrix.one_apply_eq] using hU i
  rw [left_candidate_entry,hRow]
  rfl

end NLARootInitialCandidateAlgebra
end
