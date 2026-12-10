module

public import SpectralRegularisation.Implementation.RootSeedCoordinateEmbeddingWork

@[expose] public section

/-! Canonical sparse two-coordinate matrices, with no indexing equivalence
assumed by the endpoint. The equivalence is constructed mathematically from
two distinct coordinates; its complement order is not a runtime parameter.
These identities still do not assert an executed Hessenberg loop. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedSparsePair
open DeterministicSpectralRegularisation Matrix
open NLARootSeedPairAlgebra NLARootSeedPairNormalization
open NLARootSeedBlockEmbedding NLARootSeedCoordinateEmbedding
open scoped Matrix.Norms.L2Operator ComplexConjugate

def complementOrder {n : ℕ} (i j : Fin n) : ℕ :=
  Fintype.card {k : Fin n // k≠i ∧ k≠j}

def pairSplit {n : ℕ} (i j : Fin n) (hij : i≠j) :
    Fin n≃Fin 2 ⊕ {k : Fin n // k≠i ∧ k≠j} where
  toFun k := if hki : k=i then Sum.inl 0 else
    if hkj : k=j then Sum.inl 1 else Sum.inr ⟨k,hki,hkj⟩
  invFun := Sum.elim (fun a : Fin 2 => if a=0 then i else j) Subtype.val
  left_inv k := by
    by_cases hki : k=i
    · simp [hki]
    · by_cases hkj : k=j
      · simp [hki,hkj,hij.symm]
      · simp [hki,hkj,hij.symm]
  right_inv z := by
    rcases z with a|k
    · fin_cases a <;> simp [hij,hij.symm]
    · simp [k.property.1,k.property.2]

def coordinateEquiv {n : ℕ} (i j : Fin n) (hij : i≠j) :
    Fin n≃Fin 2 ⊕ Fin (complementOrder i j) :=
  (pairSplit i j hij).trans (Equiv.sumCongr (Equiv.refl (Fin 2)) (Fintype.equivFin _))

theorem coordinateEquiv_first {n : ℕ} (i j : Fin n) (hij : i≠j) :
    coordinateEquiv i j hij i=Sum.inl 0 := by
  simp [coordinateEquiv,pairSplit,Equiv.sumCongr]

theorem coordinateEquiv_second {n : ℕ} (i j : Fin n) (hij : i≠j) :
    coordinateEquiv i j hij j=Sum.inl 1 := by
  simp [coordinateEquiv,pairSplit,Equiv.sumCongr,hij.symm]

def sparsePair {n : ℕ} (i j : Fin n) (M : PairMatrix) : CMatrix n :=
  fun row col =>
    if row=i then if col=i then M 0 0 else if col=j then M 0 1 else 0
    else if row=j then if col=i then M 1 0 else if col=j then M 1 1 else 0
    else if row=col then 1 else 0

theorem equivalence_other_image {n m : ℕ} (i j : Fin n)
    (e : Fin n≃Fin 2 ⊕ Fin m) (hi : e i=Sum.inl 0) (hj : e j=Sum.inl 1)
    (k : Fin n) (hki : k≠i) (hkj : k≠j) : ∃c,e k=Sum.inr c := by
  rcases h : e k with a|c
  · fin_cases a
    · exact (hki (e.injective (h.trans hi.symm))).elim
    · exact (hkj (e.injective (h.trans hj.symm))).elim
  · exact ⟨c,rfl⟩

theorem sparsePair_eq_along_of_images {n m : ℕ} (i j : Fin n) (hij : i≠j)
    (e : Fin n≃Fin 2 ⊕ Fin m) (hi : e i=Sum.inl 0) (hj : e j=Sum.inl 1)
    (M : PairMatrix) : sparsePair i j M=alongEquiv e M := by
  ext row col
  by_cases hri : row=i
  · subst row
    by_cases hci : col=i
    · subst col; simp [sparsePair,alongEquiv,extendPair,hi]
    · by_cases hcj : col=j
      · subst col; simp [sparsePair,alongEquiv,extendPair,hi,hj,hij.symm]
      · rcases equivalence_other_image i j e hi hj col hci hcj with ⟨c,hc⟩
        simp [sparsePair,alongEquiv,extendPair,hi,hc,hci,hcj]
  · by_cases hrj : row=j
    · subst row
      by_cases hci : col=i
      · subst col; simp [sparsePair,alongEquiv,extendPair,hi,hj,hij.symm]
      · by_cases hcj : col=j
        · subst col; simp [sparsePair,alongEquiv,extendPair,hi,hj,hij.symm]
        · rcases equivalence_other_image i j e hi hj col hci hcj with ⟨c,hc⟩
          simp [sparsePair,alongEquiv,extendPair,hj,hc,hci,hcj,hij.symm]
    · rcases equivalence_other_image i j e hi hj row hri hrj with ⟨r,hr⟩
      by_cases hci : col=i
      · subst col; simp [sparsePair,alongEquiv,extendPair,hi,hr,hri,hrj]
      · by_cases hcj : col=j
        · subst col; simp [sparsePair,alongEquiv,extendPair,hj,hr,hri,hrj]
        · rcases equivalence_other_image i j e hi hj col hci hcj with ⟨c,hc⟩
          have hrc : r=c↔row=col := by
            have he : e row=e col↔row=col := e.injective.eq_iff
            simpa only [hr,hc,Sum.inr.injEq] using he
          simp [sparsePair,alongEquiv,extendPair,hr,hc,hri,hrj,hci,hcj,Matrix.one_apply,hrc]

theorem sparsePair_eq_along {n : ℕ} (i j : Fin n) (hij : i≠j) (M : PairMatrix) :
    sparsePair i j M=alongEquiv (coordinateEquiv i j hij) M := by
  exact sparsePair_eq_along_of_images i j hij (coordinateEquiv i j hij)
    (coordinateEquiv_first i j hij) (coordinateEquiv_second i j hij) M

theorem sparsePair_one {n : ℕ} (i j : Fin n) (hij : i≠j) :
    sparsePair i j 1=1 := by
  rw [sparsePair_eq_along i j hij,alongEquiv_one]

theorem sparsePair_mul {n : ℕ} (i j : Fin n) (hij : i≠j) (M N : PairMatrix) :
    sparsePair i j M*sparsePair i j N=sparsePair i j (M*N) := by
  simp only [sparsePair_eq_along i j hij,alongEquiv_mul]

theorem sparsePair_left_norm {n : ℕ} (i j : Fin n) (hij : i≠j)
    (a b : ℂ) (s : ℝ) (hE : 0<energy a b) (hLower : energy a b≤s^2) :
    ‖sparsePair i j (left a b s)‖≤1 := by
  rw [sparsePair_eq_along i j hij]
  exact alongEquiv_left_norm _ a b s hE hLower

theorem sparsePair_right_norm {n : ℕ} (i j : Fin n) (hij : i≠j)
    (a b : ℂ) (s eps : ℝ) (hE : 0<energy a b) (heps : 0≤eps)
    (hUpper : s^2≤(1+eps)^2*energy a b) :
    ‖sparsePair i j (right a b s)‖≤1+eps := by
  rw [sparsePair_eq_along i j hij]
  exact alongEquiv_right_norm _ a b s eps hE heps hUpper

theorem sparsePair_left_inverse {n : ℕ} (i j : Fin n) (hij : i≠j)
    (a b : ℂ) (s : ℝ) (hs : s≠0) (hE : energy a b≠0) :
    sparsePair i j (left a b s)*sparsePair i j (right a b s)=1 := by
  simp only [sparsePair_eq_along i j hij]
  exact alongEquiv_left_inverse _ a b s hs hE

theorem sparsePair_right_inverse {n : ℕ} (i j : Fin n) (hij : i≠j)
    (a b : ℂ) (s : ℝ) (hs : s≠0) (hE : energy a b≠0) :
    sparsePair i j (right a b s)*sparsePair i j (left a b s)=1 := by
  simp only [sparsePair_eq_along i j hij]
  exact alongEquiv_right_inverse _ a b s hs hE

theorem sparse_rational_elimination_bounds {n : ℕ} (i j : Fin n) (hij : i≠j)
    (a b : ℂ) (s eps : ℝ) (hs : s≠0) (hE : 0<energy a b) (heps : 0≤eps)
    (hLower : energy a b≤s^2) (hUpper : s^2≤(1+eps)^2*energy a b) :
    sparsePair i j (left a b s)*sparsePair i j (right a b s)=1 ∧
    sparsePair i j (right a b s)*sparsePair i j (left a b s)=1 ∧
    ‖sparsePair i j (left a b s)‖≤1 ∧ ‖sparsePair i j (right a b s)‖≤1+eps := by
  simpa only [sparsePair_eq_along i j hij] using
    coordinate_rational_elimination_bounds (coordinateEquiv i j hij) a b s eps hs hE heps hLower hUpper

end NLARootSeedSparsePair
end
