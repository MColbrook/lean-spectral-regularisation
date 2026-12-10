module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

theorem norm_via (x y z:ℂ):‖x-z‖≤‖x-y‖+‖y-z‖:=by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem axis_next (w x:ℝ) (hw:0<w):
    axisKey (w/2) x=2*axisKey w x+(if x<axisCenter w (axisKey w x) then 0 else 1):=by
  have h:=axis_half_open w x hw
  unfold axisKey at h
  have pos:0<w/2:=by linarith
  unfold axisKey at ⊢
  apply Int.floor_eq_iff.mpr
  split_ifs with next
  · push_cast
    constructor
    · apply (le_div_iff₀ pos).2;unfold axisCenter at h next;linarith
    · apply (div_lt_iff₀ pos).2;unfold axisCenter at h next;linarith
  · push_cast
    constructor
    · apply (le_div_iff₀ pos).2;unfold axisCenter at h next;linarith
    · apply (div_lt_iff₀ pos).2;unfold axisCenter at h next;linarith

theorem center_neighborhood {w:ℝ} (hw:0<w) (I J:GridKey) (K:ℕ)
    (close:‖cellCenter w J-cellCenter w I‖≤(K:ℝ)*w):J∈neighbors K I:=by
  have h1:|axisCenter w J.1-axisCenter w I.1|≤(K:ℝ)*w:=
    (Complex.abs_re_le_norm _).trans close
  have h2:|axisCenter w J.2-axisCenter w I.2|≤(K:ℝ)*w:=
    (Complex.abs_im_le_norm _).trans close
  have delta (a b:ℤ) (h:|axisCenter w b-axisCenter w a|≤(K:ℝ)*w):
      a-(K:ℤ)≤b ∧ b≤a+K:=by
    have eq:axisCenter w b-axisCenter w a=((b:ℝ)-(a:ℝ))*w:=by unfold axisCenter;ring
    rw [eq,abs_mul,abs_of_pos hw] at h
    have d:|(b:ℝ)-(a:ℝ)|≤K:=(mul_le_mul_iff_left₀ hw).mp h
    have e:=abs_le.mp d
    constructor
    · exact_mod_cast (show (a:ℝ)-(K:ℝ)≤b by linarith)
    · exact_mod_cast (show (b:ℝ)≤(a:ℝ)+(K:ℝ) by linarith)
  obtain ⟨r,s⟩:=delta I.1 J.1 h1
  obtain ⟨t,u⟩:=delta I.2 J.2 h2
  exact (mem_neighbors K I J).2 ⟨r,s,t,u⟩

theorem near_child_center {w:ℝ} (hw:0<w) (z x:ℂ)
    (near:‖z-cellCenter (2*w) (sourceKey (2*w) x)‖≤8*(2*w)):
    ‖z-cellCenter w (sourceKey w x)‖≤19*w:=by
  have small:=source_inside_disk w x hw
  have large:=source_inside_disk (2*w) x (by linarith)
  have one:=norm_via z (cellCenter (2*w) (sourceKey (2*w) x)) x
  have two:=norm_via z x (cellCenter w (sourceKey w x))
  rw [norm_sub_rev (cellCenter (2*w) (sourceKey (2*w) x)) x] at one
  linarith

theorem active_cell_key {w:ℝ} (hw:0<w) (z:ℂ) (I:GridKey)
    (active:‖z-cellCenter w I‖≤19*w):I∈neighbors 20 (sourceKey w z):=by
  have inside:=source_inside_disk w z hw
  apply center_neighborhood hw
  have h:=norm_via (cellCenter w I) z (cellCenter w (sourceKey w z))
  rw [norm_sub_rev (cellCenter w I) z] at h
  norm_num
  linarith

/-- Simultaneous features at coarse and fine widths use only source
labels in one fixed coarse-grid neighborhood. -/
theorem common_target_neighbors {w v:ℝ} (hw:0<w) (hv:0<v) (fine:v≤w) (z x:ℂ) (I J:GridKey)
    (coarse:‖z-cellCenter w I‖≤19*w) (active:‖z-cellCenter v J‖≤19*v)
    (inside:‖x-cellCenter v J‖≤v):sourceKey w x∈neighbors 40 I:=by
  refine center_neighborhood hw I (sourceKey w x) 40 ?_
  have place:=source_inside_disk w x hw
  have h1:=norm_via x (cellCenter v J) z
  have h2:=norm_via x z (cellCenter w I)
  have h3:=norm_via (cellCenter w (sourceKey w x)) x (cellCenter w I)
  rw [norm_sub_rev (cellCenter v J) z] at h1
  rw [norm_sub_rev (cellCenter w (sourceKey w x)) x] at h3
  norm_num
  linarith
end NLARootBatch.MomentGeometry
end
