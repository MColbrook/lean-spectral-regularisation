module

public import SpectralRegularisation.Implementation.CoefficientHullWork
public import SpectralRegularisation.Implementation.HullCoefficientStreamWork

@[expose] public section

noncomputable section

namespace NLACoefficientHullMemory

open Polynomial NLAHullWordStack NLAHullCoefficientStream NLAUpperHullGeometry
open scoped Classical

/-- Ordinary interleaved coefficient storage, with no computed support or
    hull certificate in the input contract. -/
def CoefficientWords (p : ℂ[X]) (memory : ℕ → ℝ) (base count : ℕ) : Prop :=
  ∀ i < count, Complex.mk (memory (base+2*i)) (memory (base+2*i+1)) = p.coeff i

theorem squareWord_of_coefficients (p : ℂ[X]) (memory : ℕ → ℝ) (base count i : ℕ)
    (hWords : CoefficientWords p memory base count) (hi : i < count) :
    squareWord memory base i = Complex.normSq (p.coeff i) := by
  rw [squareWord_normSq,hWords i hi]

theorem squareWord_positive (p : ℂ[X]) (memory : ℕ → ℝ) (base count i : ℕ)
    (hWords : CoefficientWords p memory base count) (hi : i < count) :
    0 < squareWord memory base i ↔ p.coeff i ≠ 0 := by
  rw [squareWord_pos_iff,hWords i hi]

/-- The half-log norm-square interpretation uses Mathlib's norm-square and
    log-of-power identities; the RAM controller never evaluates logarithms. -/
theorem coefficient_log_vertex (p : ℂ[X]) (memory : ℕ → ℝ) (base count i : ℕ)
    (hWords : CoefficientWords p memory base count) (hi : i < count) :
    toLogVertex (coefficientVertex memory base i) = NLACoefficientHull.coefficientVertex p i := by
  have hSquare := squareWord_of_coefficients p memory base count i hWords hi
  simp [toLogVertex,coefficientVertex,NLACoefficientHull.coefficientVertex,hSquare,
    Complex.normSq_eq_norm_sq,Real.log_pow]

theorem support_reconstruct (memory : ℕ → ℝ) (base start count : ℕ) :
    supportVertices memory base start count =
      ((supportVertices memory base start count).map Prod.fst).map (coefficientVertex memory base) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [supportVertices]
    split_ifs
    · simp only [List.map_cons,coefficientVertex,Prod.fst]
      rw [← ih]
    · exact ih (start+1)

theorem support_index_mem (memory : ℕ → ℝ) (base start count i : ℕ) :
    i ∈ (supportVertices memory base start count).map Prod.fst ↔
      start ≤ i ∧ i < start+count ∧ 0 < squareWord memory base i := by
  induction count generalizing start with
  | zero => simp [supportVertices]; omega
  | succ count ih =>
    rw [supportVertices]
    by_cases hPos : 0 < squareWord memory base start
    · simp only [if_pos hPos,List.map_cons,coefficientVertex,Prod.fst,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨hl,hu,hp⟩)
        · exact ⟨le_rfl,by omega,hPos⟩
        · exact ⟨by omega,by omega,hp⟩
      · rintro ⟨hl,hu,hp⟩
        by_cases he : i = start
        · exact Or.inl he
        · exact Or.inr ⟨by omega,by omega,hp⟩
    · simp only [if_neg hPos,ih]
      constructor
      · rintro ⟨hl,hu,hp⟩
        exact ⟨by omega,by omega,hp⟩
      · rintro ⟨hl,hu,hp⟩
        have he : i ≠ start := by intro he; subst i; exact hPos hp
        exact ⟨by omega,by omega,hp⟩

theorem support_indices_sorted (memory : ℕ → ℝ) (base start count : ℕ) :
    ((supportVertices memory base start count).map Prod.fst).SortedLT := by
  apply List.Pairwise.sortedLT
  simpa only [List.pairwise_map] using supportVertices_ordered memory base start count

theorem positive_indices_eq (p : ℂ[X]) (memory : ℕ → ℝ) (base count : ℕ)
    (hWords : CoefficientWords p memory base count) (hDegree : p.natDegree < count) :
    (supportVertices memory base 1 (count-1)).map Prod.fst = NLACoefficientHull.coefficientIndices p := by
  apply (support_indices_sorted memory base 1 (count-1)).eq_of_mem_iff (p.support.erase 0).sortedLT_sort
  intro i
  change i ∈ (supportVertices memory base 1 (count-1)).map Prod.fst ↔ i ∈ NLACoefficientHull.coefficientIndices p
  rw [support_index_mem,NLACoefficientHull.coefficientIndices_mem]
  have hCount : 0 < count := by omega
  constructor
  · rintro ⟨hl,hu,hp⟩
    exact ⟨by omega,(squareWord_positive p memory base count i hWords (by omega)).mp hp⟩
  · rintro ⟨hi,hp⟩
    have hBound := (Polynomial.le_natDegree_of_ne_zero hp).trans_lt hDegree
    exact ⟨by omega,by omega,(squareWord_positive p memory base count i hWords hBound).mpr hp⟩

theorem positive_points_eq (p : ℂ[X]) (memory : ℕ → ℝ) (base count : ℕ)
    (hWords : CoefficientWords p memory base count) (hDegree : p.natDegree < count) :
    (supportVertices memory base 1 (count-1)).map toLogVertex = NLACoefficientHull.coefficientPoints p := by
  rw [support_reconstruct,List.map_map,positive_indices_eq p memory base count hWords hDegree]
  unfold NLACoefficientHull.coefficientPoints
  apply List.map_congr_left
  intro i hi
  have hCoefficient := (NLACoefficientHull.coefficientIndices_mem p i).mp hi
  have hBound := (Polynomial.le_natDegree_of_ne_zero hCoefficient.2).trans_lt hDegree
  exact coefficient_log_vertex p memory base count i hWords hBound

theorem all_points_eq (p : ℂ[X]) (memory : ℕ → ℝ) (base count : ℕ)
    (hWords : CoefficientWords p memory base count) (hDegree : p.natDegree < count)
    (hp0 : p.coeff 0 ≠ 0) :
    (supportVertices memory base 0 count).map toLogVertex =
      NLACoefficientHull.coefficientVertex p 0 :: NLACoefficientHull.coefficientPoints p := by
  have hCount : 0 < count := by omega
  have hPositive : 0 < squareWord memory base 0 := (squareWord_positive p memory base count 0 hWords hCount).mpr hp0
  have hCountEq : count = (count-1)+1 := by omega
  rw [hCountEq,supportVertices,if_pos hPositive,List.map_cons]
  exact congrArg₂ List.cons (coefficient_log_vertex p memory base count 0 hWords hCount)
    (positive_points_eq p memory base count hWords hDegree)

theorem scanned_hull_eq (p : ℂ[X]) (memory : ℕ → ℝ) (base count : ℕ)
    (hWords : CoefficientWords p memory base count) (hDegree : p.natDegree < count)
    (hp0 : p.coeff 0 ≠ 0) :
    (scanWords (supportVertices memory base 0 count) []).map toLogVertex = NLACoefficientHull.coefficientHull p := by
  rw [scanWords_log_image,all_points_eq p memory base count hWords hDegree hp0]
  simp [NLACoefficientHull.coefficientHull,scanHull,insertVertex]

end NLACoefficientHullMemory

end
