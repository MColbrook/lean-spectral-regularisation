module

public import SpectralRegularisation.Implementation.RootBatchReferenceFinestLeafWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGatherWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
theorem neighbor_center_bound (w:ℝ)(hw:0<w)(I J:GridKey)(hit:J∈neighbors 20 I):
    ‖cellCenter w J-cellCenter w I‖≤40*w:=by
  obtain ⟨xl,xu,yl,yu⟩:=(mem_neighbors 20 I J).mp hit
  have axis (a b:ℤ)(lo:a-20≤b)(hi:b≤a+20):|axisCenter w b-axisCenter w a|≤20*w:=by
    have lo':(a:ℝ)-20≤b:=by exact_mod_cast lo
    have hi':(b:ℝ)≤a+20:=by exact_mod_cast hi
    have H:|(b:ℝ)-a|≤20:=abs_le.mpr ⟨by linarith,by linarith⟩
    rw [show axisCenter w b-axisCenter w a=((b:ℝ)-a)*w by unfold axisCenter;ring,abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right H hw.le
  have u:=axis _ _ xl xu
  have v:=axis _ _ yl yu
  have q:=Complex.norm_le_abs_re_add_abs_im (cellCenter w J-cellCenter w I)
  change ‖cellCenter w J-cellCenter w I‖≤|axisCenter w J.1-axisCenter w I.1|+|axisCenter w J.2-axisCenter w I.2| at q
  linarith
theorem finest_window_unique {k τ:ℕ}(x:Fin k→ℂ)(I:GridKey)(i j:Fin k)
    (sep:∀ l m:Fin k,l≠m → ((2:ℝ)^τ)⁻¹≤‖x l-x m‖)
    (hi:sourceKey (cellWidth (τ+14)) (x i)∈neighbors 20 I)
    (hj:sourceKey (cellWidth (τ+14)) (x j)∈neighbors 20 I):i=j:=by
  let w:=cellWidth (τ+14)
  have pos:0<w:=cell_width_positive _
  have near (l:Fin k)(mem:sourceKey w (x l)∈neighbors 20 I):‖x l-cellCenter w I‖≤41*w:=by
    have v:=source_inside_disk w (x l) pos
    have u:=neighbor_center_bound w pos I _ mem
    have p:=norm_via (x l) (cellCenter w (sourceKey w (x l))) (cellCenter w I);linarith
  by_contra different
  have l:=near i hi
  have r:=near j hj
  have q:=norm_via (x i) (cellCenter w I) (x j);rw [norm_sub_rev (cellCenter w I) (x j)] at q
  have small:w=((2:ℝ)^τ)⁻¹/2048:=finest_width τ
  have apart:=sep i j different;have inv:0<((2:ℝ)^τ)⁻¹:=by positivity
  linarith
theorem finest_local_list {k τ:ℕ}(x:Fin k→ℂ)(z:ℂ)(xs:List (Fin k))
    (sep:∀ l m:Fin k,l≠m → ((2:ℝ)^τ)⁻¹≤‖x l-x m‖)(nd:xs.Nodup)
    (contains:∀ i,i∈xs ↔ sourceKey (cellWidth (τ+14)) (x i)∈neighbors 20 (sourceKey (cellWidth (τ+14)) z)):
    xs.length≤1 ∧ ∀ i,firstFar z (x i) (τ+14)=none → i∈xs:=by
  constructor
  · cases xs with
    | nil=>simp
    | cons i rest=>
      cases rest with
      | nil=>simp
      | cons j r=>
        have no:=List.nodup_cons.mp nd
        have hi:=(contains i).mp (by simp)
        have hj:=(contains j).mp (by simp)
        exact False.elim (no.1 (by rw [finest_window_unique x _ i j sep hi hj];simp))
  · intro i near;exact (contains i).mpr (unresolved_in_target_window x z i near)
end NLARootBatch.LocalTarget
end
