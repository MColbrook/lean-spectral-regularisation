module

public import SpectralRegularisation.Implementation.RootBatchReconstructedProjectorMarksWork
public import SpectralRegularisation.Implementation.RootBatchMatchedVectorSlackWork

@[expose] public section

/-! Convert the mixed reconstruction's absolute error at its own working
scale to the relative error needed by the physical sign computation.
A positive scale attached to each stored direction is independent of
the scale on the other side of the same eigendirection. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation

theorem reconstructed_relative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (obs node truth : E) (P tol : ℝ) (pp : 0<P) (tp : 0≤tol) (sized : P≤4*‖truth‖)
    (obsErr : ‖obs-((P⁻¹:ℝ):ℂ) • node‖≤tol)
    (nodeErr : ‖node-truth‖≤tol*‖truth‖) :
    ‖(P:ℂ) • obs-truth‖≤(5*tol)*‖truth‖ := by
  have moved : (P:ℂ) • obs-node=(P:ℂ) • (obs-((P⁻¹:ℝ):ℂ) • node):=by
    rw [smul_sub,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ pp.ne',Complex.ofReal_one,one_smul]
  have per : ‖(P:ℂ) • obs-node‖≤P*tol:=by
    rw [moved,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp]
    exact mul_le_mul_of_nonneg_left obsErr pp.le
  calc
    _ ≤ ‖(P:ℂ) • obs-node‖+‖node-truth‖:=by simpa only [dist_eq_norm] using dist_triangle ((P:ℂ) • obs) node truth
    _ ≤ P*tol+tol*‖truth‖:=add_le_add per nodeErr
    _ ≤ (4*‖truth‖)*tol+tol*‖truth‖:=by gcongr
    _ = _:=by ring

def rescaledRead {n m : ℕ} (obs : Fin m→EuclideanSpace ℂ (Fin n)) (P : Fin m→ℝ) (i : Fin m) :=
  ((P i:ℝ):ℂ) • obs i

theorem rescaled_computed {n m k : ℕ} (l r : Fin m→EuclideanSpace ℂ (Fin n)) (P Q : Fin m→ℝ) (mem : ℕ→ℝ)
    (sig : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>star (l i j)) (fun j i=>star (r i j)) mem k) :
    ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>star (rescaledRead l P i j)) (fun j i=>star (rescaledRead r Q i j)) mem k := by
  have h:=rescale_stored_signs _ _ (fun i=>(P i:ℂ)) (fun i=>(Q i:ℂ)) mem sig
  simpa [rescaledRead,PiLp.smul_apply,smul_eq_mul,mul_comm] using h

theorem reconstructed_scaled_phase {n m : ℕ} (obs node truth : Fin m→EuclideanSpace ℂ (Fin n)) (P : Fin m→ℝ)
    (nz : ∀ i,truth i≠0) (p : ∀ i,0<P i) (size : ∀ i,P i≤4*‖truth i‖)
    (obsErr : ∀ i,‖obs i-(((P i)⁻¹:ℝ):ℂ) • node i‖≤1/(10000*(n:ℝ)^2))
    (nodeErr : ∀ i,‖node i-truth i‖≤(1/(10000*(n:ℝ)^2))*‖truth i‖) :
    phaseAccurate (scaledFamily (rescaledRead obs P) truth) truth := by
  intro i
  refine ⟨1,by simp,?_⟩
  rw [one_smul]
  apply scaled_error _ _ nz _
  intro j
  have e:=reconstructed_relative (obs j) (node j) (truth j) (P j) _ (p j) (by positivity) (size j) (obsErr j) (nodeErr j)
  apply e.trans
  gcongr
  by_cases h : n=0
  · simp [h]
  · have pos : 0<(n:ℝ)^2:=by exact_mod_cast (show 0<n^2 by positivity)
    apply (le_div_iff₀ (by positivity : 0<(100:ℝ)*(n:ℝ)^2)).2
    field_simp
    nlinarith
end NLARootBatch.Gather
end
