module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

theorem parent_axis_key (w x:ℝ) (hw:0<w):axisKey (w/2) x /2=axisKey w x:=by
  rw [axis_next w x hw];split_ifs <;> omega

theorem ancestor_key {x y:ℂ} {h k:ℕ} (depth:h≤k)
    (same:sourceKey (cellWidth k) x=sourceKey (cellWidth k) y):
    sourceKey (cellWidth h) x=sourceKey (cellWidth h) y:=by
  induction k with
  | zero=>
    have eq:h=0:=by omega
    simpa only [eq] using same
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le depth with eq|lt
    · simpa only [eq] using same
    · apply ih (by omega)
      apply Prod.ext
      · have hr:=congrArg (fun K:GridKey=>K.1/2) same
        change axisKey (cellWidth (k+1)) x.re/2=axisKey (cellWidth (k+1)) y.re/2 at hr
        rw [cell_width_split,parent_axis_key _ _ (cell_width_positive _),parent_axis_key _ _ (cell_width_positive _)] at hr
        exact hr
      · have hi:=congrArg (fun K:GridKey=>K.2/2) same
        change axisKey (cellWidth (k+1)) x.im/2=axisKey (cellWidth (k+1)) y.im/2 at hi
        rw [cell_width_split,parent_axis_key _ _ (cell_width_positive _),parent_axis_key _ _ (cell_width_positive _)] at hi
        exact hi

theorem first_far_of_first {z x:ℂ} {k T:ℕ} (hk:k≤T) (yes:far z x k)
    (earlier:∀ t,t < k → ¬far z x t):firstFar z x T=some k:=by
  classical
  let h:∃ j:ℕ,j≤T ∧ far z x j:=⟨k,hk,yes⟩
  have a:Nat.find h≤k:=Nat.find_min' h ⟨hk,yes⟩
  have b:k≤Nat.find h:=by by_contra bad;exact earlier _ (by omega) (Nat.find_spec h).2
  simp [firstFar,h,le_antisymm a b]

theorem selected_entire_cell {z x y:ℂ} {k T:ℕ}
    (chosen:firstFar z x T=some k) (key:sourceKey (cellWidth k) y=sourceKey (cellWidth k) x):
    firstFar z y T=some k:=by
  obtain ⟨level,yes,before⟩:=first_far_some chosen
  have agrees(t:ℕ)(ht:t≤k):far z y t ↔ far z x t:=by unfold far;rw [ancestor_key ht key]
  apply first_far_of_first level ((agrees k le_rfl).mpr yes)
  intro t lt bad;exact before t lt ((agrees t lt.le).mp bad)

def acceptedKeys {d:ℕ} (x:Fin d→ℂ) (z:ℂ) (T k:ℕ):Finset GridKey:=by
  classical
  exact (Finset.univ.filter (fun i=>firstFar z (x i) T=some k)).image (fun i=>sourceKey (cellWidth k) (x i))

theorem accepted_key_iff {d:ℕ} (x:Fin d→ℂ) (z:ℂ) (T k:ℕ) (i:Fin d):
    sourceKey (cellWidth k) (x i)∈acceptedKeys x z T k ↔ firstFar z (x i) T=some k:=by
  classical
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp h
    exact selected_entire_cell (Finset.mem_filter.mp hj).2 eq.symm
  · intro yes;exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,rfl⟩

theorem accepted_keys_per_level {d:ℕ} (x:Fin d→ℂ) (z:ℂ) (T k:ℕ) (pol:∀ i,‖x i‖≤2) (zr:‖z‖≤2):
    (acceptedKeys x z T k).card≤1681:=by
  apply (Finset.card_le_card (t:=neighbors 20 (sourceKey (cellWidth k) z)) ?_).trans (neighbor_count 20 _)
  intro I inside;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp inside
  exact (selected_cell_location zr (pol j) (Finset.mem_filter.mp hj).2).1

theorem selected_feature_count {d:ℕ} (x:Fin d→ℂ) (z:ℂ) (T r s:ℕ) (pol:∀ i,‖x i‖≤2) (zr:‖z‖≤2):
    1+∑ k∈Finset.range (T+1),(acceptedKeys x z T k).card*r*s≤1+(T+1)*(1681*r*s):=by
  have sums: (∑ k∈Finset.range (T+1),(acceptedKeys x z T k).card*r*s)≤
      ∑ _k∈Finset.range (T+1),1681*r*s:=by
    apply Finset.sum_le_sum;intro k _
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_right r (accepted_keys_per_level x z T k pol zr))
  simpa using Nat.add_le_add_left sums 1
end NLARootBatch.MomentGeometry
end
