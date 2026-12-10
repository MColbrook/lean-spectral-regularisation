module
public import SpectralRegularisation.Implementation.RootAssemblyRetainedInputWork

@[expose] public section

namespace NLARootAssemblyCutoffIndices

open DeterministicSpectralRegularisation
open NLARootAssemblyRetainedInput
open scoped Matrix.Norms.L2Operator

/-- Original integer labels of the indices whose stored squared score is at most the cutoff. -/
noncomputable def retained (n : ℕ) (score : ℕ → ℝ) (q : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => score i ≤ q^2)

theorem retained_card (n : ℕ) (score : ℕ → ℝ) (q : ℝ) :
    (retained n score q).card +
      ((List.range n).filter (fun i => decide (q^2 < score i))).length = n := by
  classical
  have hc : ((Finset.range n).filter (fun i => q^2 < score i)).card =
      ((List.range n).filter (fun i => decide (q^2 < score i))).length := by
    rfl
  rw [←hc]
  have h : ((Finset.range n).filter (fun i => score i ≤ q^2)).card +
      ((Finset.range n).filter (fun i => ¬score i ≤ q^2)).card = (Finset.range n).card := by
    exact Finset.card_filter_add_card_filter_not fun i => score i ≤ q^2
  simpa [retained,not_le] using h

/-- All and only retained labels, ordered by the original integer index. -/
theorem retained_labels (n : ℕ) (score : ℕ → ℝ) (q : ℝ) :
    ∃ e : Fin (retained n score q).card ↪ Fin n,
      (∀ i j, i < j → e i < e j) ∧
      ∀ k : Fin n, (∃ i, e i = k) ↔ score k.val ≤ q^2 := by
  classical
  let S := retained n score q
  let u := S.orderEmbOfFin rfl
  have u_mem (i : Fin S.card) : u i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  let e : Fin S.card ↪ Fin n := {
    toFun := fun i => ⟨u i,Finset.mem_range.mp (Finset.mem_filter.mp (u_mem i)).1⟩
    inj' := fun i j h => u.injective (congrArg Fin.val h) }
  refine ⟨e,fun i j hij => u.strictMono hij,?_⟩
  intro k
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_filter.mp (u_mem i)).2
  · intro hk
    have hm : k.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,hk⟩
    have hrg : k.val ∈ Set.range u := by
      rw [Finset.range_orderEmbOfFin]
      exact hm
    obtain ⟨i,hi⟩ := hrg
    exact ⟨i,Fin.ext hi⟩

end NLARootAssemblyCutoffIndices
