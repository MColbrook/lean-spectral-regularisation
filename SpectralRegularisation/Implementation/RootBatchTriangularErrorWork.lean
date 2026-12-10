module

public import SpectralRegularisation.Implementation.RootBatchFourPackedComponentsWork
public import SpectralRegularisation.Implementation.RootBatchFarTwelveDigitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
open scoped BigOperators

def groupEntry (mat : Bool→ℕ→ℕ→ℝ) (i j : ℕ) : ℂ:=⟨mat false i j,mat true i j⟩
def splitInput (s : MachineState) (j : ℕ) : ℂ:=⟨rawComponent s false j,rawComponent s true j⟩
def referenceDot (mat : Bool→ℕ→ℕ→ℝ) (v : ℕ→ℂ) (w i : ℕ) : ℂ:=∑ j∈Finset.range w,groupEntry mat i j*v j

theorem reference_dot_error (mat : Bool→ℕ→ℕ→ℝ) (x y : ℕ→ℂ) (w i : ℕ) (E : ℝ) (ep : 0≤E)
    (bounds : ∀ b j,j<w → |mat b i j|≤1) (inputs : ∀ j<w,‖x j-y j‖≤E) :
    ‖referenceDot mat x w i-referenceDot mat y w i‖≤(w:ℝ)*(2*E) := by
  unfold referenceDot;rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.range w,‖groupEntry mat i j*x j-groupEntry mat i j*y j‖:=norm_sum_le _ _
    _ ≤ ∑ _j∈Finset.range w,2*E:=by
      apply Finset.sum_le_sum
      intro j hj;rw [←mul_sub,norm_mul]
      have bound:=Complex.norm_le_abs_re_add_abs_im (groupEntry mat i j)
      have m : ‖groupEntry mat i j‖≤2:=by
        apply bound.trans;change |mat false i j|+|mat true i j|≤2
        linarith only [bounds false j (Finset.mem_range.mp hj),bounds true j (Finset.mem_range.mp hj)]
      exact mul_le_mul m (inputs j (Finset.mem_range.mp hj)) (norm_nonneg _) (by norm_num)
    _ = _:=by simp

theorem scaled_mesh_error (N b : ℕ) (n2 : 2≤N) (budget : (2*N)^4≤2^b) :
    16*rowTolerance N b≤1/(1000000*(N:ℝ)^12) := by
  have n : (2:ℝ)≤N:=by exact_mod_cast n2
  have cap : (2*(N:ℝ))^4≤groupScale b:=by unfold groupScale;exact_mod_cast budget
  have one : (1:ℝ)≤groupScale b:=by unfold groupScale;exact_mod_cast (Nat.one_le_pow b 2 (by decide))
  have tol : 0≤rowTolerance N b:=by unfold rowTolerance groupMesh groupScale;positivity
  apply le_trans _ (off_pole_group_error12 (N:ℝ) (groupScale b) n cap)
  change 16*rowTolerance N b≤4*groupScale b*(4*rowTolerance N b)
  nlinarith only [mul_nonneg (sub_nonneg.mpr one) tol]

theorem propagated_block_error (s : MachineState) (N b w i : ℕ) (n2 : 2≤N) (width : w≤N)
    (budget : (2*N)^4≤2^b) (mat : Bool→ℕ→ℕ→ℝ) (y : ℕ→ℂ) (observed : ℂ)
    (entries : ∀ p j,j<w → |mat p i j|≤1)
    (quant : ‖observed-trueComplexProduct s w mat i‖≤4*rowTolerance N b)
    (words : ∀ j<w,‖splitInput s j-y j‖≤1/(1000000*(N:ℝ)^12)) :
    ‖(4:ℂ)*observed-4*referenceDot mat y w i‖≤1/(100000*(N:ℝ)^10) := by
  let E:=1/(1000000*(N:ℝ)^12)
  have ep : 0≤E:=by dsimp [E];positivity
  have nr : (2:ℝ)≤N:=by exact_mod_cast n2
  have np : 0<(N:ℝ):=by linarith
  have wid : (w:ℝ)≤N:=by exact_mod_cast width
  have diff:=reference_dot_error mat (splitInput s) y w i E ep entries words
  change ‖trueComplexProduct s w mat i-referenceDot mat y w i‖≤(w:ℝ)*(2*E) at diff
  have limit:=scaled_mesh_error N b n2 budget
  change 16*rowTolerance N b≤E at limit
  have elem:=dist_triangle observed (trueComplexProduct s w mat i) (referenceDot mat y w i)
  simp only [dist_eq_norm] at elem
  have raw : ‖(4:ℂ)*observed-4*referenceDot mat y w i‖≤(1+8*(N:ℝ))*E:=by
    rw [←mul_sub,norm_mul];norm_num
    have lift:=mul_le_mul_of_nonneg_right wid ep
    nlinarith only [elem,quant,diff,limit,lift]
  apply raw.trans
  have nz : (N:ℝ)≠0:=np.ne'
  have cap : 1+8*(N:ℝ)≤10*(N:ℝ)^2:=by nlinarith only [nr,sq_nonneg ((N:ℝ)-1)]
  apply (mul_le_mul_of_nonneg_right cap ep).trans
  dsimp only [E];apply le_of_eq;field_simp [nz];ring
end NLARootBatch.Packed
end
