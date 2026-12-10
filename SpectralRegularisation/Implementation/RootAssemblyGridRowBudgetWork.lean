module


public import SpectralRegularisation.Implementation.RootAssemblyAdaptiveGridWork

@[expose] public section

noncomputable section
namespace NLARootAssemblyGridScan
open NLARootAssemblyAdaptiveGrid
open scoped BigOperators

def side (q : ℕ) := Finset.Icc (-(q:ℤ)) (q:ℤ)

def rowScore {I : Type} [Fintype I] (x R : I→ℝ) (a : ℤ) : ℝ :=
  ∑ i,if |(a:ℝ)-x i|≤R i then 5*R i else 0

theorem side_width (q : ℕ) : ((side q).card:ℝ)=2*(q:ℝ)+1 := by
  have e : ((side q).card:ℤ)=(q:ℤ)+1-(-(q:ℤ)) := Int.card_Icc_of_le _ _ (by omega)
  exact_mod_cast (show ((side q).card:ℤ)=2*(q:ℤ)+1 by omega)

theorem row_total {I : Type} [Fintype I] (x R : I→ℝ) (q : ℕ) (hR : ∀ i,1≤R i) :
    ∑ a ∈ side q,rowScore x R a ≤ ∑ i,25*(R i)^2 := by
  classical
  unfold rowScore
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  let mask:=(side q).filter (fun a : ℤ=>|(a:ℝ)-x i|≤R i)
  have incl : mask⊆integerWindow (x i) (R i) := fun j hj=>mem_integerWindow.mpr (Finset.mem_filter.mp hj).2
  have bound : (mask.card:ℝ) ≤ 5*R i :=
    (Nat.cast_le.mpr (Finset.card_le_card incl)).trans (card_integerWindow_le _ _ (hR i))
  have eq : (∑ a ∈ side q,if |(a:ℝ)-x i|≤R i then 5*R i else 0)=(mask.card:ℝ)*(5*R i):=by
    simp only [←Finset.sum_filter,mask,Finset.sum_const,nsmul_eq_mul]
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_right bound (by linarith [hR i] : 0≤5*R i)]

theorem exists_row {I : Type} [Fintype I] (x R : I→ℝ) (q : ℕ) (hR : ∀ i,1≤R i)
    (budget : (∑ i,25*(R i)^2)<(2*(q:ℝ)+1)^2) :
    ∃ a∈side q,rowScore x R a<2*(q:ℝ)+1 := by
  classical
  by_contra! h
  have one:=(Finset.sum_le_sum h : (∑ _a∈side q,(2*(q:ℝ)+1))≤∑ a∈side q,rowScore x R a)
  simp only [Finset.sum_const,nsmul_eq_mul,side_width] at one
  nlinarith only [one,(row_total x R q hR).trans_lt budget]

theorem choose_column {I : Type} [Fintype I] (x y R : I→ℝ) (q : ℕ) (a : ℤ) (hR : ∀ i,1≤R i)
    (row : rowScore x R a<2*(q:ℝ)+1) : ∃ b∈side q,∀ i,R i<max (|(a:ℝ)-x i|) (|(b:ℝ)-y i|) := by
  classical
  let marks (i : I) := if |(a:ℝ)-x i|≤R i then integerWindow (y i) (R i) else ∅
  let union := Finset.univ.biUnion marks
  have each (i : I) : ((marks i).card:ℝ)≤(if |(a:ℝ)-x i|≤R i then 5*R i else 0):=by
    by_cases h : |(a:ℝ)-x i|≤R i
    · simpa [marks,h] using card_integerWindow_le (y i) (R i) (hR i)
    · simp [marks,h]
  have sub : (union.card:ℝ)≤rowScore x R a := calc
    _ ≤ ((∑ i, (marks i).card : ℕ):ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=Finset.univ) (t:=marks))
    _ = ∑ i,((marks i).card:ℝ) := by push_cast;rfl
    _ ≤ _ := Finset.sum_le_sum fun i _=>each i
  have small : union.card<(side q).card:=by exact_mod_cast (sub.trans_lt (row.trans_eq (side_width q).symm))
  obtain ⟨b,hb,out⟩:=Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨b,hb,?_⟩
  intro i
  by_contra! bad
  have vals:=max_le_iff.mp bad
  apply out
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  simpa only [marks,if_pos vals.1] using mem_integerWindow.mpr vals.2

end NLARootAssemblyGridScan
end
