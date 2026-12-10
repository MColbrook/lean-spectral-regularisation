module

public import SpectralRegularisation.Implementation.FastL1TreeLabelSetWork
public import SpectralRegularisation.Implementation.FastL1TopTwoMathWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCellDataWork

@[expose] public section

/-! Dynamic meaning at every complete-tree level. Progress=cutoff marks
exactly the completed levels of the actual descent. The active set and
rank/label map are mathematical history, never supplied runtime tables. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeMeaning
open NLAFastL1TreeShape NLAFastL1TreeLabelSet NLAFastL1TopTwo NLAFastL1TopTwoCellData

def Full (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ e,e ≤ D → ∀ row,row<2^e → ∃ a b,Cell memory (treeBase+9*nodeIndex e row) f a b ∧
    BestTwo f (active∩nodeLabels n row (D-e) labels) a b

def Progress (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ)
    (active : Finset ℕ) (j cutoff : ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ e,e ≤ D → ∀ row,row<2^e → ∃ a b,Cell memory (treeBase+9*nodeIndex e row) f a b ∧
    BestTwo f ((if e<cutoff then insert j active else active)∩nodeLabels n row (D-e) labels) a b

theorem progress_zero (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ)
    (active : Finset ℕ) (j : ℕ) (memory : ℕ → ℝ) (h : Full D n treeBase labels f active memory) :
    Progress D n treeBase labels f active j 0 memory := by
  intro e he row hr
  simpa only [Nat.not_lt_zero,if_false] using h e he row hr

theorem progress_final (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ)
    (active : Finset ℕ) (j : ℕ) (memory : ℕ → ℝ)
    (h : Progress D n treeBase labels f active j (D+1) memory) :
    Full D n treeBase labels f (insert j active) memory := by
  intro e he row hr
  simpa only [if_pos (by omega : e<D+1)] using h e he row hr

theorem full_empty (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ) (memory : ℕ → ℝ)
    (hCells : ∀ i,i<2*2^D-1 → Cell memory (treeBase+9*i) f none none) :
    Full D n treeBase labels f ∅ memory := by
  intro e he row hr
  have hTop : nodeIndex e row<2*2^D-1:=by
    have hBound:=(node_bounds e row hr).2
    have hPow : 2^(e+1) ≤ 2^(D+1):=Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hPow
    omega
  exact ⟨none,none,hCells _ hTop,by simpa using empty_best f⟩

end NLAFastL1TreeMeaning
end
