module

public import SpectralRegularisation.Implementation.HullScanRefinementWork
public import SpectralRegularisation.Implementation.TropicalRootCertificateWork
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

namespace NLACoefficientHull

open Polynomial NLAUpperHullGeometry NLAUpperHullHinge NLAHullScanRefinement
open NLATropicalRootCertificate
open scoped BigOperators

def coefficientVertex (p : ℂ[X]) (i : ℕ) : Vertex := (i, Real.log ‖p.coeff i‖)

def coefficientIndices (p : ℂ[X]) : List ℕ := (p.support.erase 0).sort

def coefficientPoints (p : ℂ[X]) : List Vertex :=
  (coefficientIndices p).map (coefficientVertex p)

def coefficientHull (p : ℂ[X]) : List Vertex :=
  scanHull (coefficientPoints p) [coefficientVertex p 0]

theorem coefficientIndices_mem (p : ℂ[X]) (i : ℕ) :
    i ∈ coefficientIndices p ↔ 0 < i ∧ p.coeff i ≠ 0 := by
  simp [coefficientIndices, Nat.pos_iff_ne_zero]

theorem coefficientPoints_mem (p : ℂ[X]) (v : Vertex) :
    v ∈ coefficientPoints p ↔ ∃ i, 0 < i ∧ p.coeff i ≠ 0 ∧ v = coefficientVertex p i := by
  simp only [coefficientPoints, List.mem_map]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, (coefficientIndices_mem p i).mp hi |>.1,
      (coefficientIndices_mem p i).mp hi |>.2, hv.symm⟩
  · rintro ⟨i, hi, hp, hv⟩
    exact ⟨i, (coefficientIndices_mem p i).mpr ⟨hi,hp⟩, hv.symm⟩

theorem coefficientPoints_ordered (p : ℂ[X]) :
    (coefficientPoints p).Pairwise (fun a b => a.1 < b.1) := by
  have h := (p.support.erase 0).sortedLT_sort.pairwise
  simpa only [coefficientPoints, coefficientIndices, List.pairwise_map, coefficientVertex] using h

theorem coefficientPoints_positive (p : ℂ[X]) (v : Vertex) (h : v ∈ coefficientPoints p) :
    0 < v.1 := by
  obtain ⟨i,hi,hp,rfl⟩ := (coefficientPoints_mem p v).mp h
  exact hi

theorem coefficientHull_good (p : ℂ[X]) :
    (coefficientHull p).Pairwise (fun b a => a.1 < b.1) ∧
      strictHull (coefficientHull p) ∧ zeroBased (coefficientHull p) := by
  apply scanHull_good _ _ (coefficientPoints_ordered p) (by simp) (by trivial)
    (by simp [zeroBased, coefficientVertex])
  intro v hv a ha
  have ha' : a = coefficientVertex p 0 := by simpa using ha
  subst a
  exact coefficientPoints_positive p v hv

theorem coefficientHull_constantBase (p : ℂ[X]) :
    constantBase (coefficientHull p) (Real.log ‖p.coeff 0‖) := by
  apply scanHull_constantBase
  rfl

theorem coefficientHull_nonempty (p : ℂ[X]) : coefficientHull p ≠ [] := by
  intro h
  have hb := coefficientHull_constantBase p
  rw [h] at hb
  exact hb.elim

theorem envelope_le (vertices : List Vertex) (base t H : ℝ)
    (hBase : base ≤ H) (hAll : ∀ v ∈ vertices, lineValue v t ≤ H) :
    envelope base vertices t ≤ H := by
  induction vertices with
  | nil => exact hBase
  | cons v rest ih =>
    apply max_le (hAll v (by simp))
    exact ih (fun w hw => hAll w (List.mem_cons_of_mem v hw))

theorem base_le_envelope (vertices : List Vertex) (base t : ℝ) :
    base ≤ envelope base vertices t := by
  induction vertices with
  | nil => exact le_rfl
  | cons v rest ih => exact ih.trans (le_max_right _ _)

theorem line_le_envelope (vertices : List Vertex) (base t : ℝ) (v : Vertex)
    (hv : v ∈ vertices) : lineValue v t ≤ envelope base vertices t := by
  induction vertices with
  | nil => simp at hv
  | cons w rest ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The support list, constructed directly from p, has exactly the actual
    logarithmic coefficient envelope. No maximizing index is supplied. -/
theorem coefficient_envelope_eq (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0) (t : ℝ) :
    logCoefficientEnvelope p t = envelope (Real.log ‖p.coeff 0‖) (coefficientPoints p) t := by
  apply le_antisymm
  · have hp : p ≠ 0 := by intro h; simp [h] at hp0
    obtain ⟨i,hi,hDegree,hMax,hAll⟩ := exists_maximizing_coefficient p hp t
    rw [hMax]
    by_cases h0 : i = 0
    · subst i
      simpa [coefficientLine] using base_le_envelope (coefficientPoints p) (Real.log ‖p.coeff 0‖) t
    · exact line_le_envelope (coefficientPoints p) _ t (coefficientVertex p i)
        ((coefficientPoints_mem p _).mpr ⟨i,Nat.pos_of_ne_zero h0,hi,rfl⟩)
  · apply envelope_le
    · simpa [coefficientLine] using coefficientLine_le_envelope p 0 t hp0
    · intro v hv
      obtain ⟨i,hi,hp,rfl⟩ := (coefficientPoints_mem p v).mp hv
      exact coefficientLine_le_envelope p i t hp

theorem coefficientHull_envelope (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0) (t : ℝ) :
    envelope (Real.log ‖p.coeff 0‖) (coefficientHull p) t = logCoefficientEnvelope p t := by
  rw [coefficientHull, scanHull_envelope]
  simpa [envelope, coefficientVertex, lineValue] using (coefficient_envelope_eq p hp0 t).symm

theorem insertVertex_head (stack : List Vertex) (v : Vertex) :
    ∃ tail, insertVertex stack v = v::tail := by
  induction stack with
  | nil => exact ⟨[],by simp [insertVertex]⟩
  | cons b tail ih =>
    cases tail with
    | nil => exact ⟨[b],by simp [insertVertex]⟩
    | cons a rest =>
      rw [insertVertex]
      split_ifs with h
      · exact ih
      · exact ⟨b::a::rest,rfl⟩

theorem scanHull_member (points stack : List Vertex) (w : Vertex)
    (hw : w ∈ scanHull points stack) : w ∈ stack ∨ w ∈ points := by
  induction points generalizing stack with
  | nil => exact Or.inl hw
  | cons v rest ih =>
    rcases ih (insertVertex stack v) hw with hStack | hRest
    · rcases insertVertex_member stack v w hStack with hV | hOld
      · exact Or.inr (List.mem_cons.mpr (Or.inl hV))
      · exact Or.inl hOld
    · exact Or.inr (List.mem_cons_of_mem v hRest)

theorem scanHull_head_covers (points stack : List Vertex)
    (hOrder : points.Pairwise (fun a b => a.1 < b.1))
    (b : Vertex) (tail : List Vertex) (hHead : scanHull points stack = b::tail)
    (w : Vertex) (hw : w ∈ points) : w.1 ≤ b.1 := by
  induction points generalizing stack b tail w with
  | nil => simp at hw
  | cons v rest ih =>
    cases rest with
    | nil =>
      have hw' : w = v := by simpa using hw
      subst w
      obtain ⟨rs,hV⟩ := insertVertex_head stack v
      have hh : v::rs = b::tail := by simpa [scanHull,hV] using hHead
      exact (congrArg Prod.fst (List.cons.inj hh).1).le
    | cons a rest =>
      rcases List.mem_cons.mp hw with hV | hRest
      · subst w
        have ha := ih (insertVertex stack v) hOrder.tail b tail hHead a (by simp)
        exact ((List.pairwise_cons.mp hOrder).1 a (by simp)).le.trans ha
      · exact ih (insertVertex stack v) hOrder.tail b tail hHead w hRest

theorem coefficientHull_head_degree (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0)
    (b : Vertex) (tail : List Vertex) (hHead : coefficientHull p = b::tail) : b.1 = p.natDegree := by
  have hMember : b ∈ coefficientHull p := by rw [hHead]; simp
  have hUpper : b.1 ≤ p.natDegree := by
    rcases scanHull_member (coefficientPoints p) [coefficientVertex p 0] b hMember with hSeed | hPoint
    · have hb : b = coefficientVertex p 0 := by simpa using hSeed
      simp [hb,coefficientVertex]
    · obtain ⟨i,hi,hpi,rfl⟩ := (coefficientPoints_mem p b).mp hPoint
      exact Polynomial.le_natDegree_of_ne_zero hpi
  have hLower : p.natDegree ≤ b.1 := by
    by_cases hn : p.natDegree = 0
    · simp [hn]
    · have hp : p ≠ 0 := by intro h; simp [h] at hp0
      have hCoeff : p.coeff p.natDegree ≠ 0 := by
        simpa only [Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hp
      have hTop : coefficientVertex p p.natDegree ∈ coefficientPoints p :=
        (coefficientPoints_mem p _).mpr ⟨p.natDegree,Nat.pos_of_ne_zero hn,hCoeff,rfl⟩
      exact scanHull_head_covers (coefficientPoints p) [coefficientVertex p 0]
        (coefficientPoints_ordered p) b tail hHead _ hTop
  exact le_antisymm hUpper hLower

/-- A computed coefficient hull supplies the graph identity. All edge
    multiplicities and its complete coefficient support are derived. -/
theorem coefficientHull_hinge_identity (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0) :
    ∃ b tail, coefficientHull p = b::tail ∧
      b.1 = p.natDegree ∧ (hullBreaks (b::tail)).length = p.natDegree ∧
      ∀ t, logCoefficientEnvelope p t = b.2 + hingeSum (hullBreaks (b::tail)) t := by
  cases h : coefficientHull p with
  | nil => exact (coefficientHull_nonempty p h).elim
  | cons b tail =>
    have hg := coefficientHull_good p
    rw [h] at hg
    have hb := coefficientHull_constantBase p
    rw [h] at hb
    have hDegree := coefficientHull_head_degree p hp0 b tail h
    refine ⟨b,tail,rfl,hDegree,(hullBreaks_length b tail hg.1 hg.2.2).trans hDegree,?_⟩
    intro t
    calc
      logCoefficientEnvelope p t = envelope (Real.log ‖p.coeff 0‖) (b::tail) t := by
        simpa [h] using (coefficientHull_envelope p hp0 t).symm
      _ = vertexEnvelope (b::tail) t := (vertexEnvelope_eq_envelope b tail _ t hb).symm
      _ = b.2 + hingeSum (hullBreaks (b::tail)) t :=
        vertexEnvelope_eq_hinges b tail hg.1 hg.2.1 hg.2.2 t

/-- Sorting here specifies the same break multiset; it is not a new machine
    sorting operation or an executable logarithm comparison. -/
def sortedBreaks (xs : List ℝ) : Fin xs.length → ℝ :=
  fun i => (xs.mergeSort (· ≤ ·)).get (Fin.cast (by simp) i)

theorem sortedBreaks_monotone (xs : List ℝ) : Monotone (sortedBreaks xs) := by
  intro i j hij
  apply (List.sortedLE_mergeSort (l := xs)).monotone_get
  exact hij

theorem sortedBreaks_hingeSum (xs : List ℝ) (t : ℝ) :
    (∑ j, max t (sortedBreaks xs j)) = hingeSum xs t := by
  have hOf : List.ofFn (sortedBreaks xs) = xs.mergeSort (· ≤ ·) := by
    apply List.ext_getElem <;> simp [sortedBreaks]
  change (∑ j, max t (sortedBreaks xs j)) = (xs.map (fun x => max t x)).sum
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun x => max t x) ∘ sortedBreaks xs)).sum = _
  rw [← List.map_ofFn, hOf]
  exact ((List.mergeSort_perm xs (· ≤ ·)).map (fun x => max t x)).sum_eq

/-- The actual coefficient support and mathematical stack scan construct
    the exact sorted, multiplicity-preserving hull certificate. -/
theorem coefficientHull_certificate (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0) :
    ∃ a : ℝ, ∃ x : Fin p.natDegree → ℝ, Monotone x ∧
      ∀ t, logCoefficientEnvelope p t = a + NLATropicalRadiusComparison.hingeValue x t := by
  obtain ⟨b,tail,hHead,hDegree,hLength,hGraph⟩ := coefficientHull_hinge_identity p hp0
  rw [← hLength]
  refine ⟨b.2,sortedBreaks _,sortedBreaks_monotone _,?_⟩
  intro t
  rw [hGraph]
  congr 1
  exact (sortedBreaks_hingeSum (hullBreaks (b::tail)) t).symm

end NLACoefficientHull

end
