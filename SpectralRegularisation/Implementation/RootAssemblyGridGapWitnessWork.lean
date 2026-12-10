module


public import SpectralRegularisation.Implementation.RootAssemblyGridGeometricWork
public import SpectralRegularisation.Implementation.RootAssemblyGapPackingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open scoped BigOperators

def l1 (z : ℂ) : ℝ := |z.re|+|z.im|

theorem gap_sandwich (z : ℂ) : ‖z‖≤l1 z ∧ l1 z≤2*‖z‖ :=
  ⟨Complex.norm_le_abs_re_add_abs_im _,by unfold l1;linarith [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]⟩

/-- Distances are compared as squared norms, while the selected witness is
read through the real and imaginary absolute values, as in the manuscript. -/
theorem witness_estimate {n p : ℕ} (β : Fin n→ℂ) (label : Fin p→Fin n)
    (j : Fin p→Fin n) (σ : Fin p→ℝ) (nonneg : ∀ i,0≤σ i)
    (identity : ∀ i, σ i ^ 2 = Complex.normSq (β (label i)-β (j i))) :
    ∀ i,σ i≤l1 (β (label i)-β (j i)) ∧ l1 (β (label i)-β (j i))≤2*σ i := by
  intro i
  have eq : σ i=‖β (label i)-β (j i)‖ := by
    have q:=Complex.sq_norm (β (label i)-β (j i))
    have s:=identity i
    nlinarith only [q,s,nonneg i,norm_nonneg (β (label i)-β (j i))]
  rw [eq]
  exact gap_sandwich _

/-- Area bound for a subset of a simple old spectrum of norm at most two,
using the actual nearest full-spectrum indices as gap witnesses. -/
theorem old_packing {n p : ℕ} (hp : p≤n) (β : Fin n→ℂ) (label : Fin p→Fin n)
    (unique : Function.Injective label) (j : Fin p→Fin n) (bound : ∀ k,‖β k‖≤2)
    (near : ∀ i k,k≠label i → ‖β (label i)-β (j i)‖≤‖β (label i)-β k‖) :
    (∑ i,‖β (label i)-β (j i)‖^2)≤64 := by
  apply (NLARootAssemblyGapPacking.gap_packing hp (fun i=>β (label i)) (fun i=>‖β (label i)-β (j i)‖)
    (fun _=>norm_nonneg _) _ (fun i=>bound (label i)) _).1
  · intro i;exact (norm_sub_le _ _).trans (by linarith [bound (label i),bound (j i)])
  · intro i k ne
    rw [dist_eq_norm]
    exact near i (label k) (fun u=>ne (unique u.symm))

end NLARootAssemblyGridRadius
end
