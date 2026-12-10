module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRealTableWork

@[expose] public section

/-! The two independent dyadic meshes in a mixed-precision group give
a concrete entrywise error for the packed matrix-vector product. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

theorem component_mesh_bounds (x e : ℝ) (H : ℕ) (ep : 0<e) (inside : -(H:ℝ)*e≤x ∧ x≤(H:ℝ)*e) :
    -(H:ℤ)≤meshInt x e ∧ meshInt x e≤(H:ℤ) ∧ |x-(meshInt x e:ℝ)*e|≤e := by
  have low : ((-(H:ℤ):ℤ):ℝ)*e≤x:=by simpa using inside.1
  have floorlow : -(H:ℤ)≤meshInt x e:=Int.le_floor.mpr ((le_div_iff₀ ep).2 low)
  have fl : (meshInt x e:ℝ)≤x/e:=Int.floor_le _
  have fu : x/e<(meshInt x e:ℝ)+1:=Int.lt_floor_add_one _
  have down:=(le_div_iff₀ ep).1 fl
  have before:=(div_lt_iff₀ ep).1 fu
  have top : (meshInt x e:ℝ)≤H:=(mul_le_mul_iff_left₀ ep).mp (down.trans inside.2)
  exact ⟨floorlow,by exact_mod_cast top,by rw [abs_of_nonneg (by linarith)];nlinarith only [before]⟩

theorem mixed_row_error (n : ℕ) (a x : ℕ→ℝ) (u v : ℕ→ℤ) (e d U V : ℝ) (ep : 0≤e)
    (am : ∀ j<n,|a j-e*(u j:ℝ)|≤e) (xm : ∀ j<n,|x j-d*(v j:ℝ)|≤d)
    (ub : ∀ j<n,|e*(u j:ℝ)|≤U) (vb : ∀ j<n,|x j|≤V) :
    |(∑ j∈Finset.range n,a j*x j)-(e*d)*(∑ j∈Finset.range n,(u j:ℝ)*(v j:ℝ))|≤(n:ℝ)*(e*V+U*d) := by
  have err (j : ℕ) (hj : j<n) : |a j*x j-(e*d)*((u j:ℝ)*(v j:ℝ))|≤e*V+U*d:=by
    rw [show a j*x j-(e*d)*((u j:ℝ)*(v j:ℝ))=(a j-e*(u j:ℝ))*x j+(e*(u j:ℝ))*(x j-d*(v j:ℝ)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (am j hj) (vb j hj) (abs_nonneg _) ep)
      (mul_le_mul (ub j hj) (xm j hj) (abs_nonneg _) ((abs_nonneg _).trans (ub j hj)))
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.range n,|a j*x j-(e*d)*((u j:ℝ)*(v j:ℝ))|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.range n,(e*V+U*d):=Finset.sum_le_sum (fun j hj=>err j (Finset.mem_range.mp hj))
    _ = _:=by simp [mul_add]

end NLARootBatch.Packed
end
