module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem axis_key_bounds (h:ℕ) (x:ℝ) (rad:|x|≤2):0≤axisKey (cellWidth h) x ∧ axisKey (cellWidth h) x<(2:ℤ)^h:=by
  induction h with
  | zero=>
    have zr:‖(x:ℂ)‖≤2:=by simpa using rad
    have q:axisKey (cellWidth 0) x=0:=congrArg Prod.fst (root_key zr)
    simp [q]
  | succ h ih=>
    rw [cell_width_split,axis_next _ _ (cell_width_positive h),pow_succ]
    split_ifs <;> omega

def cellCode (h:ℕ) (I:GridKey):ℤ:=I.1*(2:ℤ)^h+I.2
def inGrid (h:ℕ) (I:GridKey):Prop:=
  0≤I.1 ∧ I.1<(2:ℤ)^h ∧ 0≤I.2 ∧ I.2<(2:ℤ)^h

theorem source_key_in_grid (h:ℕ) (x:ℂ) (rad:‖x‖≤2):inGrid h (sourceKey (cellWidth h) x):=by
  have re:=axis_key_bounds h x.re ((Complex.abs_re_le_norm x).trans rad)
  have im:=axis_key_bounds h x.im ((Complex.abs_im_le_norm x).trans rad)
  exact ⟨re.1,re.2,im⟩

theorem cell_code_injective {h:ℕ} {I J:GridKey} (ii:inGrid h I) (jj:inGrid h J) (eq:cellCode h I=cellCode h J):I=J:=by
  let B:ℤ:=2^h
  have bp:0<B:=by dsimp [B];positivity
  rcases ii with ⟨_,_,il,iu⟩
  rcases jj with ⟨_,_,jl,ju⟩
  change I.1*B+I.2=J.1*B+J.2 at eq
  change I.2<B at iu;change J.2<B at ju
  have row:I.1=J.1:=by
    by_contra ne
    rcases lt_or_gt_of_ne ne with less|more
    · have cmp:=mul_le_mul_of_nonneg_right (show I.1+1≤J.1 by omega) bp.le
      nlinarith
    · have cmp:=mul_le_mul_of_nonneg_right (show J.1+1≤I.1 by omega) bp.le
      nlinarith
  apply Prod.ext row
  rw [row] at eq;omega
end NLARootBatch.MomentGeometry
end
