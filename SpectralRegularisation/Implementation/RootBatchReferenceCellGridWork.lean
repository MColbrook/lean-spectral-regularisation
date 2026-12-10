module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellOverlapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

def cellWidth (level:ℕ):ℝ:=8/(2:ℝ)^level
def axisKey (w x:ℝ):ℤ:=⌊(x+4)/w⌋
def sourceKey (w:ℝ) (x:ℂ):GridKey:=(axisKey w x.re,axisKey w x.im)
def axisCenter (w:ℝ) (k:ℤ):ℝ:=-4+((k:ℝ)+1/2)*w
def cellCenter (w:ℝ) (I:GridKey):ℂ:=⟨axisCenter w I.1,axisCenter w I.2⟩

theorem cell_width_positive (level:ℕ):0<cellWidth level:=by unfold cellWidth;positivity
theorem cell_width_split (level:ℕ):cellWidth (level+1)=cellWidth level/2:=by unfold cellWidth;rw [pow_succ];ring

theorem axis_half_open (w x:ℝ) (hw:0<w):
    axisCenter w (axisKey w x)-w/2≤x ∧ x<axisCenter w (axisKey w x)+w/2:=by
  have lo:=Int.floor_le ((x+4)/w)
  have hi:=Int.lt_floor_add_one ((x+4)/w)
  have L:((axisKey w x:ℤ):ℝ)*w≤x+4:=(le_div_iff₀ hw).mp lo
  have H:x+4<(((axisKey w x:ℤ):ℝ)+1)*w:=(div_lt_iff₀ hw).mp hi
  unfold axisCenter
  constructor <;> linarith

theorem source_inside_disk (w:ℝ) (x:ℂ) (hw:0<w):‖x-cellCenter w (sourceKey w x)‖≤w:=by
  have r:=axis_half_open w x.re hw
  have i:=axis_half_open w x.im hw
  have rb:|(x-cellCenter w (sourceKey w x)).re|≤w/2:=by
    change |x.re-axisCenter w (axisKey w x.re)|≤_;rw [abs_le];constructor <;> linarith
  have ib:|(x-cellCenter w (sourceKey w x)).im|≤w/2:=by
    change |x.im-axisCenter w (axisKey w x.im)|≤_;rw [abs_le];constructor <;> linarith
  have h:=Complex.norm_le_abs_re_add_abs_im (x-cellCenter w (sourceKey w x))
  linarith

/-- The fixed root square has side eight. All source and target nodes of
modulus at most two lie strictly away from its exterior boundary. -/
theorem root_key {x:ℂ} (bound:‖x‖≤2):sourceKey (cellWidth 0) x=(0,0):=by
  have axis (y:ℝ) (hy:|y|≤2):axisKey (cellWidth 0) y=0:=by
    have h:=abs_le.mp hy
    apply Int.floor_eq_iff.mpr
    norm_num [cellWidth]
    constructor <;> linarith
  exact Prod.ext (axis _ ((Complex.abs_re_le_norm x).trans bound)) (axis _ ((Complex.abs_im_le_norm x).trans bound))

theorem finest_width (τ:ℕ):cellWidth (τ+14)=((2:ℝ)^τ)⁻¹/2048:=by
  unfold cellWidth
  rw [pow_add]
  norm_num
  ring
end NLARootBatch.MomentGeometry
end
