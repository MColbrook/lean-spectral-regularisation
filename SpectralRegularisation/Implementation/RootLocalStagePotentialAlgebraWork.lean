module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Explicit Frobenius penalty algebra and logarithmic retention. The old
entry-sum and matrix-trace definitions are reused with attribution to the
accepted Solution; no matrix norm instance is changed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

theorem complex_square_add (a b t : ℂ) :
    ‖a+t*b‖^2=‖a‖^2+2*(t*(star a*b)).re+‖t‖^2*‖b‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem trace_cross {n : ℕ} (E F : CMatrix n) :
    Matrix.trace (Eᴴ*F)=∑ i,∑ j,star (E i j)*F i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem complex_sum_re {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i∈s,f i).re=∑ i∈s,(f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,Complex.add_re,ih]

theorem frobenius_add_smul {n : ℕ} (E F : CMatrix n) (t : ℂ) :
    frobeniusSquared (E+t • F)=frobeniusSquared E+
      2*(t*Matrix.trace (Eᴴ*F)).re+‖t‖^2*frobeniusSquared F := by
  simp only [frobeniusSquared,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    complex_square_add,trace_cross]
  simp only [Finset.sum_add_distrib,Finset.mul_sum,complex_sum_re]

theorem phase_identity (p : Parameters) (x : Point p.n) (F F0 : CMatrix p.n) (z : ℂ) :
    potential p (phasePoint p x F F0 z)-potential p x=
      Real.log ‖(phasePoint p x F F0 z).B.charpoly.discr‖-
      Real.log ‖x.B.charpoly.discr‖-(coefficient p x.E F0*z).re-
      nu p*p.radius^2*‖z‖^2*frobeniusSquared F0 := by
  simp only [potential,phasePoint,frobenius_add_smul,coefficient,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive,mul_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem correction_loss (p : Parameters) (x : Point p.n) (C : CMatrix p.n)
    (hNonzero : x.B.charpoly.discr≠0)
    (hRetention : (9/10:ℝ)*‖x.B.charpoly.discr‖ ≤ ‖(x.B+C).charpoly.discr‖) :
    potential p (corrected x C) ≥ potential p x+Real.log (9/10:ℝ) := by
  have hx : 0<‖x.B.charpoly.discr‖ := norm_pos_iff.mpr hNonzero
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<9/10) hx) hRetention
  rw [Real.log_mul (by norm_num : (9/10:ℝ)≠0) (ne_of_gt hx)] at hlog
  simp only [potential,corrected]
  linarith

theorem starter_and_correction_loss (p : Parameters) (x y z : Point p.n)
    (hNonzero : x.B.charpoly.discr≠0) (hEy : y.E=x.E) (hEz : z.E=y.E)
    (hStart : (1-1/(500*(p.n:ℝ)^3))*‖x.B.charpoly.discr‖ ≤ ‖y.B.charpoly.discr‖)
    (hCorrect : (9/10:ℝ)*‖y.B.charpoly.discr‖ ≤ ‖z.B.charpoly.discr‖) :
    potential p z > potential p x-2 := by
  have hn : (2:ℝ)≤p.n := by exact_mod_cast p.order
  have hn3 : (8:ℝ)≤(p.n:ℝ)^3 := by nlinarith [sq_nonneg ((p.n:ℝ)-2)]
  have hden : 0<500*(p.n:ℝ)^3 := by positivity
  have hinv : 1/(500*(p.n:ℝ)^3)≤1/10 := (div_le_iff₀ hden).2 (by nlinarith)
  have hx : 0<‖x.B.charpoly.discr‖ := norm_pos_iff.mpr hNonzero
  have hy : (9/10:ℝ)*‖x.B.charpoly.discr‖≤‖y.B.charpoly.discr‖ := by nlinarith
  have hhalf : (1/2:ℝ)*‖x.B.charpoly.discr‖≤‖z.B.charpoly.discr‖ := by nlinarith
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<1/2) hx) hhalf
  rw [Real.log_mul (by norm_num : (1/2:ℝ)≠0) (ne_of_gt hx)] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hhalfLog : Real.log (1/2:ℝ) ≥ -1 := by
    rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv]
    linarith
  simp only [potential,hEz,hEy]
  linarith

end NLARootLocalStagePotential
end
