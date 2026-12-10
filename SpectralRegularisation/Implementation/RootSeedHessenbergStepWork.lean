module

public import SpectralRegularisation.Implementation.RootSeedSparsePairWork

@[expose] public section

/-! Entrywise actions for an actual two-coordinate Hessenberg similarity.
The two selected coordinates are arbitrary distinct physical coordinates.
Execution of array updates is verified separately. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergStep
open DeterministicSpectralRegularisation Matrix
open NLARootSeedPairAlgebra NLARootSeedPairNormalization NLARootSeedSparsePair
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem left_action_first {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (col : Fin n) :
    (sparsePair i j M*H) i col=M 0 0*H i col+M 0 1*H j col := by
  classical
  have term (k : Fin n) :
      sparsePair i j M i k*H k col=
        (if k=i then M 0 0*H i col else 0)+
        (if k=j then M 0 1*H j col else 0) := by
    by_cases hki : k=i
    · subst k; simp [sparsePair,hij,hij.symm]
    · by_cases hkj : k=j
      · subst k; simp [sparsePair,hij,hij.symm]
      · simp [sparsePair,hki,hkj]
  rw [Matrix.mul_apply]
  calc
    _ = ∑k : Fin n, ((if k=i then M 0 0*H i col else 0)+(if k=j then M 0 1*H j col else 0)) :=
      Finset.sum_congr rfl (fun k _ => term k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem left_action_second {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (col : Fin n) :
    (sparsePair i j M*H) j col=M 1 0*H i col+M 1 1*H j col := by
  classical
  have term (k : Fin n) :
      sparsePair i j M j k*H k col=
        (if k=i then M 1 0*H i col else 0)+
        (if k=j then M 1 1*H j col else 0) := by
    by_cases hki : k=i
    · subst k; simp [sparsePair,hij,hij.symm]
    · by_cases hkj : k=j
      · subst k; simp [sparsePair,hij,hij.symm]
      · simp [sparsePair,hki,hkj,hij.symm]
  rw [Matrix.mul_apply]
  calc
    _ = ∑k : Fin n, ((if k=i then M 1 0*H i col else 0)+(if k=j then M 1 1*H j col else 0)) :=
      Finset.sum_congr rfl (fun k _ => term k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem left_action_other {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (row col : Fin n)
    (hri : row≠i) (hrj : row≠j) :
    (sparsePair i j M*H) row col=H row col := by
  classical
  have term (k : Fin n) :
      sparsePair i j M row k*H k col=if k=row then H row col else 0 := by
    by_cases hk : k=row
    · subst k; simp [sparsePair,hri,hrj]
    · simp [sparsePair,hri,hrj,hk,Ne.symm hk]
  simp only [Matrix.mul_apply]
  simp_rw [term]
  simp

theorem right_action_first {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (row : Fin n) :
    (H*sparsePair i j M) row i=H row i*M 0 0+H row j*M 1 0 := by
  classical
  have term (k : Fin n) :
      H row k*sparsePair i j M k i=
        (if k=i then H row i*M 0 0 else 0)+
        (if k=j then H row j*M 1 0 else 0) := by
    by_cases hki : k=i
    · subst k; simp [sparsePair,hij,hij.symm]
    · by_cases hkj : k=j
      · subst k; simp [sparsePair,hij,hij.symm]
      · simp [sparsePair,hki,hkj]
  rw [Matrix.mul_apply]
  calc
    _ = ∑k : Fin n, ((if k=i then H row i*M 0 0 else 0)+(if k=j then H row j*M 1 0 else 0)) :=
      Finset.sum_congr rfl (fun k _ => term k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem right_action_second {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (row : Fin n) :
    (H*sparsePair i j M) row j=H row i*M 0 1+H row j*M 1 1 := by
  classical
  have term (k : Fin n) :
      H row k*sparsePair i j M k j=
        (if k=i then H row i*M 0 1 else 0)+
        (if k=j then H row j*M 1 1 else 0) := by
    by_cases hki : k=i
    · subst k; simp [sparsePair,hij,hij.symm]
    · by_cases hkj : k=j
      · subst k; simp [sparsePair,hij,hij.symm]
      · simp [sparsePair,hki,hkj]
  rw [Matrix.mul_apply]
  calc
    _ = ∑k : Fin n, ((if k=i then H row i*M 0 1 else 0)+(if k=j then H row j*M 1 1 else 0)) :=
      Finset.sum_congr rfl (fun k _ => term k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem right_action_other {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) (row col : Fin n)
    (hci : col≠i) (hcj : col≠j) :
    (H*sparsePair i j M) row col=H row col := by
  classical
  have term (k : Fin n) :
      H row k*sparsePair i j M k col=if k=col then H row col else 0 := by
    by_cases hki : k=i
    · subst k; simp [sparsePair,hci,hcj,hij,hij.symm,Ne.symm hci]
    · by_cases hkj : k=j
      · subst k; simp [sparsePair,hci,hcj,hij,hij.symm,Ne.symm hcj]
      · by_cases hk : k=col
        · subst k; simp [sparsePair,hci,hcj]
        · simp [sparsePair,hki,hkj,hk]
  simp only [Matrix.mul_apply]
  simp_rw [term]
  simp

theorem left_annihilates {n : ℕ} (i j : Fin n) (hij : i≠j)
    (H : CMatrix n) (col : Fin n) (a b : ℂ) (s : ℝ)
    (ha : H i col=a) (hb : H j col=b) :
    (sparsePair i j (left a b s)*H) j col=0 := by
  rw [left_action_second i j hij,ha,hb]
  simp [left,coefficient,Matrix.smul_apply,Algebra.smul_def]
  ring

theorem similarity_annihilates {n : ℕ} (i j : Fin n) (hij : i≠j)
    (H : CMatrix n) (col : Fin n) (a b : ℂ) (s : ℝ) (N : PairMatrix)
    (ha : H i col=a) (hb : H j col=b) (hci : col≠i) (hcj : col≠j) :
    ((sparsePair i j (left a b s)*H)*sparsePair i j N) j col=0 := by
  rw [right_action_other i j hij N _ j col hci hcj]
  exact left_annihilates i j hij H col a b s ha hb

theorem similarity_zero_column {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M N : PairMatrix) (H : CMatrix n) (row col : Fin n)
    (hci : col≠i) (hcj : col≠j) (hi : H i col=0) (hj : H j col=0) :
    ((sparsePair i j M*H)*sparsePair i j N) row col=H row col := by
  rw [right_action_other i j hij N _ row col hci hcj]
  by_cases hri : row=i
  · subst row
    rw [left_action_first i j hij,hi,hj]
    simp
  · by_cases hrj : row=j
    · subst row
      rw [left_action_second i j hij,hi,hj]
      simp
    · exact left_action_other i j hij M H row col hri hrj

theorem similarity_other_entry {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M N : PairMatrix) (H : CMatrix n) (row col : Fin n)
    (hri : row≠i) (hrj : row≠j) (hci : col≠i) (hcj : col≠j) :
    ((sparsePair i j M*H)*sparsePair i j N) row col=H row col := by
  rw [right_action_other i j hij N _ row col hci hcj]
  exact left_action_other i j hij M H row col hri hrj

def hessenbergPrefix {n : ℕ} (H : CMatrix n) (t : ℕ) : Prop :=
  ∀row col : Fin n, col.val<t → col.val+1<row.val → H row col=0

theorem similarity_preserves_prefix {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M N : PairMatrix) (H : CMatrix n) (t : ℕ)
    (hH : hessenbergPrefix H t) (hi : t+1≤ i.val) (hj : t+1≤ j.val) :
    hessenbergPrefix ((sparsePair i j M*H)*sparsePair i j N) t := by
  intro row col hct hcr
  have hci : col≠i := by
    intro he; have hh := congrArg Fin.val he; omega
  have hcj : col≠j := by
    intro he; have hh := congrArg Fin.val he; omega
  have hzeroi : H i col=0 := hH i col hct (by omega)
  have hzeroj : H j col=0 := hH j col hct (by omega)
  rw [similarity_zero_column i j hij M N H row col hci hcj hzeroi hzeroj]
  exact hH row col hct hcr

theorem hessenbergPrefix_advance {n : ℕ} (H : CMatrix n) (col : Fin n)
    (hH : hessenbergPrefix H col.val)
    (hcol : ∀row : Fin n, col.val+1<row.val → H row col=0) :
    hessenbergPrefix H (col.val+1) := by
  intro row c hct hcr
  by_cases hc : c.val<col.val
  · exact hH row c hc hcr
  · have hval : c.val=col.val := by omega
    have heq : c=col := Fin.ext hval
    subst c
    exact hcol row hcr

end NLARootSeedHessenbergStep
end
