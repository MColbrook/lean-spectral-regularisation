module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

def CellSlice.members {n:ℕ} {x:Fin n→ℂ} {h l u B:ℕ} {I:GridKey} {mem:ℕ→ℝ}
    (s:CellSlice x h I l u B mem):Fin (u-l) ≃ {i:Fin n // sourceKey (cellWidth h) (x i)=I} where
  toFun j:=
    let i:Fin n:=⟨l+j.val,by have :=j.isLt;have :=s.fit;omega⟩
    ⟨spatialPermutation x h i,(s.belongs i).mp (by dsimp [i];have :=j.isLt;omega)⟩
  invFun i:=
    let j:=(spatialPermutation x h).symm i.val
    let fit: l ≤ j.val ∧ j.val<u:=(s.belongs j).mpr (by dsimp [j];simpa using i.property)
    ⟨j.val-l,by omega⟩
  left_inv j:=by apply Fin.ext;simp
  right_inv i:=by
    apply Subtype.ext
    let j:=(spatialPermutation x h).symm i.val
    have fit: l ≤ j.val ∧ j.val<u:=(s.belongs j).mpr (by dsimp [j];simpa using i.property)
    have rr:l+(j.val-l)=j.val:=by omega
    change spatialPermutation x h (⟨l+(j.val-l),_⟩:Fin n)=i.val
    have eq:(⟨l+(j.val-l),by omega⟩:Fin n)=j:=Fin.ext rr
    exact (congrArg (spatialPermutation x h) eq).trans ((spatialPermutation x h).apply_symm_apply i.val)

theorem CellSlice.card {n:ℕ} {x:Fin n→ℂ} {h l u B:ℕ} {I:GridKey} {mem:ℕ→ℝ}
    (s:CellSlice x h I l u B mem):u-l=(Finset.univ.filter (fun i:Fin n=>sourceKey (cellWidth h) (x i)=I)).card:=by
  classical
  let ys:=Finset.univ.filter (fun i:Fin n=>sourceKey (cellWidth h) (x i)=I)
  let e:{i:Fin n // sourceKey (cellWidth h) (x i)=I} ≃ ↥ys:=
    {toFun:=fun i=>⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
     invFun:=fun i=>⟨i.val,(Finset.mem_filter.mp i.property).2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have eq:=Fintype.card_congr (s.members.trans e)
  simpa only [Fintype.card_fin,Fintype.card_coe] using eq

theorem CellSlice.physical_unique {n:ℕ} {x:Fin n→ℂ} {h l u B:ℕ} {I:GridKey} {mem:ℕ→ℝ}
    (s:CellSlice x h I l u B mem) (j:Fin (u-l)):mem (B+j.val)=((s.members j).val.val:ℝ):=by
  let i:Fin n:=⟨l+j.val,by have :=j.isLt;have :=s.fit;omega⟩
  have inside:l ≤ i.val ∧ i.val<u:=by dsimp [i];have :=j.isLt;omega
  have row:=s.labels i inside.1 inside.2
  rw [show i.val-l=j.val by dsimp [i];omega] at row
  exact row
end NLARootBatch.MomentGeometry
end
