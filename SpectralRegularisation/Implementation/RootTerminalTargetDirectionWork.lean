module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSpectraWork
public import SpectralRegularisation.Implementation.IndividualCoordinateSuccessWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialBatchTerminalGainWork

@[expose] public section

/-! Targeted terminal direction in the manuscript's paragraph on terminal
updates. The right argument is represented by an ordinary row, so both
unscaled vectors below contain the conjugates of the stored components.
Coordinate adjustment and old-root avoidance reuse the individual-step
proofs, with a different pair of nominal directions. -/
noncomputable section
set_option autoImplicit false

namespace NLARootTerminalDirection

open Matrix DeterministicSpectralRegularisation NLAIndividualCoordinateAdjustment
open scoped BigOperators Matrix.Norms.L2Operator

def length {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ j, Complex.normSq (v j))

def nominal {n : ℕ} (v : Fin n → ℂ) (c : ℝ) : Fin n → ℂ :=
  fun j => star (v j) / ((2*c:ℝ):ℂ)

/-- Word-level squared energies suffice for estimating both input norms. -/
theorem length_sq {n : ℕ} (a : Fin n → ℂ) :
    (length a)^2 = ∑ j, Complex.normSq (a j) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem nominal_length {n : ℕ} (a : Fin n → ℂ) (c : ℝ) (hc : 0 < c) :
    ‖euclidean (nominal a c)‖ = length a / (2*c) := by
  have h := EuclideanSpace.norm_sq_eq (euclidean (nominal a c))
  have denom : ‖((2*c:ℝ):ℂ)‖=2*c := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have sq : ‖euclidean (nominal a c)‖^2=(length a/(2*c))^2 := by
    rw [h,div_pow,length_sq,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change ‖star (a j) / ((2*c:ℝ):ℂ)‖^2 = _
    rw [norm_div,norm_star,denom,div_pow,Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity))).mp sq

theorem nominal_projection {n : ℕ} (a : Fin n → ℂ) (c : ℝ) (hc : 0 < c) :
    ‖∑ j, a j*nominal a c j‖=(length a)^2/(2*c) := by
  have sumEq : (∑ j, a j * nominal a c j) = (((length a)^2/(2*c):ℝ):ℂ) := by
    rw [Complex.ofReal_div,length_sq,Complex.ofReal_sum]
    unfold nominal
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc]
    congr 1
    exact Complex.mul_conj _
  rw [sumEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem targeted {n : ℕ} (hn : 1 ≤ n) (X W : CMatrix n)
    (xw : X*W=1) (wx : W*X=1) (i : Fin n) (cw cx : ℝ)
    (hw : length (W i) ≤ cw) (hw' : cw ≤ (101/100)*length (W i))
    (hx : length (fun j=>X j i) ≤ cx) (hx' : cx ≤ (101/100)*length (fun j=>X j i)) :
    let u:=nominal (W i) cw
    let v:=nominal (fun j=>X j i) cx
    let a:=adjustedColumn X W u
    let b:=adjustedRow X W v
    ‖euclidean a‖ ≤ 1 ∧ ‖euclidean b‖ ≤ 1 ∧
    (∀ j, W.mulVec a j≠0 ∧ vecMul b X j≠0) ∧
    W.mulVec a i=W.mulVec u i ∧ vecMul b X i=vecMul v X i ∧
    ‖basisProjector X W i‖/8 ≤ ‖rowOverlap (basisProjector X W i) a b‖ := by
  dsimp only
  let w := W i
  let x := fun j=>X j i
  have proj : ‖basisProjector X W i‖=length w*length x := projector_sqrt_norm X W i
  have one:=one_le_basisProjector_norm X W wx i
  rw [proj] at one
  have wp : 0<length w := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro h
    change 0=length w at h
    rw [←h,zero_mul] at one
    norm_num at one
  have xp : 0<length x := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro h
    change 0=length x at h
    rw [←h,mul_zero] at one
    norm_num at one
  have wp' : 0<cw:=wp.trans_le hw
  have xp' : 0<cx:=xp.trans_le hx
  have upper (v : Fin n→ℂ) (c : ℝ) (hc : 0<c) (h : length v ≤ c) :
      ‖euclidean (nominal v c)‖≤1/2 := by
    rw [nominal_length v c hc]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have lower (v : Fin n→ℂ) (c : ℝ) (hc : 0<c) (h : c≤(101/100)*length v) :
      (3/8)*length v≤(length v)^2/(2*c) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (∑ j, Complex.normSq (v j)))]
  have wl : ‖W.mulVec (nominal w cw) i‖=(length w)^2/(2*cw) := nominal_projection w cw wp'
  have xl : ‖vecMul (nominal x cx) X i‖=(length x)^2/(2*cx) := by
    change ‖∑ j, nominal x cx j*x j‖=_
    simpa only [mul_comm] using nominal_projection x cx xp'
  have wbound:=lower w cw wp' hw'
  have xbound:=lower x cx xp' hx'
  rw [←wl] at wbound
  rw [←xl] at xbound
  have hscale : (1:ℝ)≤2*(n:ℝ) := by exact_mod_cast (show 1≤2*n by omega)
  have same:=successful_coordinates_unchanged hn X W xw wx (nominal w cw) (nominal x cx)
    1 (by norm_num) hscale i (by change length w/(4*1) ≤ _;linarith)
    (by change length x/(4*1) ≤ _;linarith)
  have norms:=adjusted_norms_and_nonzero hn X W xw wx (nominal w cw) (nominal x cx)
    (upper w cw wp' hw) (upper x cx xp' hx)
  refine ⟨norms.1,norms.2.1,fun j=>⟨norms.2.2.1 j,norms.2.2.2 j⟩,
    same.1,same.2.1,?_⟩
  rw [same.2.2,row_overlap_factor,norm_mul,proj]
  have hp:=mul_le_mul xbound wbound (by positivity : 0≤(3/8)*length w) (norm_nonneg _)
  nlinarith [mul_nonneg wp.le xp.le]

end NLARootTerminalDirection
end
