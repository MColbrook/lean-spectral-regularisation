module

public import SpectralRegularisation.Implementation.RootBatchReferenceLocateTargetCellWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLocalCellAcceptanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem no_far_at_finest (z x:ℂ) (T:ℕ):firstFar z x T=none ↔ ¬far z x T:=by
  rw [first_far_none];constructor
  · intro below;exact below T le_rfl
  · intro near j le farj;exact near (far_at_later le farj)
theorem unresolved_in_target_window {n T:ℕ} (x:Fin n→ℂ) (z:ℂ) (i:Fin n)
    (near:firstFar z (x i) T=none):
    sourceKey (cellWidth T) (x i)∈neighbors 20 (sourceKey (cellWidth T) z):=by
  have close:=le_of_not_gt ((no_far_at_finest z (x i) T).mp near)
  change ‖z-cellCenter (cellWidth T) (sourceKey (cellWidth T) (x i))‖≤8*cellWidth T at close
  exact active_cell_key (cell_width_positive T) z _ (by have:=cell_width_positive T;linarith)
theorem finest_cell_unique {n τ:ℕ} (x:Fin n→ℂ) (sep:∀ i j:Fin n,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    {i j:Fin n} (same:sourceKey (cellWidth (τ+14)) (x i)=sourceKey (cellWidth (τ+14)) (x j)):i=j:=by
  by_contra ne
  let w:=cellWidth (τ+14)
  let c:=cellCenter w (sourceKey w (x j))
  have sameKey:sourceKey w (x i)=sourceKey w (x j):=same
  have a:‖x i-c‖≤w:=by change ‖x i-cellCenter w (sourceKey w (x j))‖≤w;rw [←sameKey];exact source_inside_disk w (x i) (cell_width_positive _)
  have b:‖c-x j‖≤w:=by rw [norm_sub_rev];exact source_inside_disk w (x j) (cell_width_positive _)
  have bound:=norm_via (x i) c (x j)
  have win: w=((2:ℝ)^τ)⁻¹/2048:=finest_width τ
  have positive:0<((2:ℝ)^τ)⁻¹:=by positivity
  have apart:=sep i j ne;linarith
theorem finest_range_size {n τ l u:ℕ} (x:Fin n→ℂ) (I:GridKey)
    (sep:∀ i j:Fin n,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖) (r:LocatedRange x (τ+14) I l u):
    u-l≤1:=by
  by_contra no
  have cap:=r.cap
  let i:Fin n:=⟨l,by omega⟩
  let j:Fin n:=⟨l+1,by omega⟩
  have wi:= (r.exactly i).mp (by dsimp [i];omega)
  have wj:= (r.exactly j).mp (by dsimp [j];omega)
  have co:=finest_cell_unique x sep (wi.trans wj.symm)
  have eq: i=j:=(spatialPermutation x (τ+14)).injective co
  have contra:=congrArg Fin.val eq;dsimp [i,j] at contra;omega
end NLARootBatch.MomentGeometry
end
