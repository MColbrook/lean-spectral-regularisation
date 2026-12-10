module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry

def far (z x:ℂ) (h:ℕ):Prop:=8*cellWidth h < ‖z-cellCenter (cellWidth h) (sourceKey (cellWidth h) x)‖
noncomputable def firstFar (z x:ℂ) (T:ℕ):Option ℕ:=by
  classical
  exact if h:∃ k:ℕ,k≤T ∧ far z x k then some (Nat.find h) else none

theorem first_far_none (z x:ℂ) (T:ℕ):firstFar z x T=none ↔ ∀ k,k≤T → ¬far z x k:=by
  classical
  unfold firstFar
  split_ifs with h
  · simp only [reduceCtorEq,false_iff];push_neg;exact h
  · simp only [true_iff];push_neg at h;exact h

theorem first_far_some {z x:ℂ} {T k:ℕ} (choice:firstFar z x T=some k):
    k≤T ∧ far z x k ∧ ∀ j,j < k → ¬far z x j:=by
  classical
  unfold firstFar at choice;split_ifs at choice with h
  · have eq:=Option.some.inj choice;subst k
    obtain ⟨inside,yes⟩:=Nat.find_spec h
    refine ⟨inside,yes,?_⟩
    intro j small matchJ
    exact Nat.find_min h small ⟨by omega,matchJ⟩

theorem selected_cell_location {z x:ℂ} {T k:ℕ} (zrad:‖z‖≤2) (xrad:‖x‖≤2)
    (choice:firstFar z x T=some k):
    sourceKey (cellWidth k) x∈neighbors 20 (sourceKey (cellWidth k) z) ∧
    ‖z-cellCenter (cellWidth k) (sourceKey (cellWidth k) x)‖≤19*cellWidth k:=by
  obtain ⟨_,yes,prior⟩:=first_far_some choice
  have dist:‖z-cellCenter (cellWidth k) (sourceKey (cellWidth k) x)‖≤19*cellWidth k:=by
    cases k with
    | zero=>
      rw [root_key xrad,←root_key zrad]
      have small:=source_inside_disk (cellWidth 0) z (cell_width_positive _)
      have pos:=cell_width_positive 0
      linarith
    | succ j=>
      have par:cellWidth j=2*cellWidth (j+1):=by rw [cell_width_split];ring
      have near:=le_of_not_gt (prior j (Nat.lt_succ_self _))
      change ‖z-cellCenter (cellWidth j) (sourceKey (cellWidth j) x)‖≤8*cellWidth j at near
      rw [par] at near
      exact near_child_center (cell_width_positive _) z x near
  exact ⟨active_cell_key (cell_width_positive _) z _ dist,dist⟩

theorem unresolved_distance {z x:ℂ} {T:ℕ} (choice:firstFar z x T=none):‖x-z‖≤9*cellWidth T:=by
  have near:=le_of_not_gt ((first_far_none z x T).mp choice T le_rfl)
  change ‖z-cellCenter (cellWidth T) (sourceKey (cellWidth T) x)‖≤8*cellWidth T at near
  have small:=source_inside_disk (cellWidth T) x (cell_width_positive _)
  have plus:=norm_via x (cellCenter (cellWidth T) (sourceKey (cellWidth T) x)) z
  rw [norm_sub_rev (cellCenter (cellWidth T) (sourceKey (cellWidth T) x)) z] at plus
  linarith

theorem unresolved_unique {d τ:ℕ} (x:Fin d→ℂ) (z:ℂ)
    (separated:∀ i j:Fin d,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖) {i j:Fin d}
    (first:firstFar z (x i) (τ+14)=none) (second:firstFar z (x j) (τ+14)=none):i=j:=by
  by_contra ne
  have apart:=separated i j ne
  have one:=unresolved_distance first
  have two:=unresolved_distance second
  rw [finest_width] at one two
  have h:=norm_via (x i) z (x j)
  rw [norm_sub_rev z (x j)] at h
  have pos:0<((2:ℝ)^τ)⁻¹:=by positivity
  linarith
end NLARootBatch.MomentGeometry
end
