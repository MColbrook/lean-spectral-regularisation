module

public import SpectralRegularisation.Implementation.RootTerminalNormWork
public import SpectralRegularisation.Implementation.RootFirstIndividualSeedSizeWork

@[expose] public section

/-! The actual first reference supplies all range estimates required by
the counted dyadic norm code. No range is given to the RAM algorithm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNorm
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLARootTerminalDirection NLARootFirstIndividualUpdate
open scoped BigOperators Matrix.Norms.L2Operator

theorem energy_window {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (i : Fin n) :
    let b:=basisExponent n p.L
    let w:=rowSquare n s i
    let x:=columnSquare n s i
    0<w ∧ w≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*w ∧
    0<x ∧ x≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*x := by
  intro b w x
  let X:=matrix n s 120002
  let W:=matrix n s 120003
  let c:=(2:ℝ)^b
  have cp : 0<c := by dsimp [c]; positivity
  have four : (4:ℝ)^b=c^2 := by dsimp [c];rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have nonw : 0≤w:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have nonx : 0≤x:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have pr := one_le_basisProjector_norm X W h.reference.inverse.2 i
  rw [NLAIndividualCoordinateAdjustment.projector_sqrt_norm] at pr
  change 1≤Real.sqrt w*Real.sqrt x at pr
  have upper:=selector_basis_size h
  have wc:= (NLARootColumnScaleBounds.row_norm_le W i).trans upper.2
  have xc:= (NLARootColumnScaleBounds.column_norm_le X i).trans upper.1
  have boundW : w ≤ c^2 := by
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,Complex.normSq_eq_norm_sq,rowSquare,w,W,c,b] using
      pow_le_pow_left₀ (norm_nonneg _) wc 2
  have boundX : x ≤ c^2 := by
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,Complex.normSq_eq_norm_sq,columnSquare,x,X,c,b] using
      pow_le_pow_left₀ (norm_nonneg _) xc 2
  have product : (1:ℝ)≤w*x := by
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) pr 2
    simpa only [one_pow,mul_pow,Real.sq_sqrt nonw,Real.sq_sqrt nonx] using sq
  rw [four]
  have wpos : 0<w := lt_of_le_of_ne nonw (by intro eq;rw [←eq,zero_mul] at product;norm_num at product)
  have xpos : 0<x := lt_of_le_of_ne nonx (by intro eq;rw [←eq,mul_zero] at product;norm_num at product)
  refine ⟨wpos,boundW,?_,xpos,boundX,?_⟩
  · exact product.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left boundX nonw)
  · exact product.trans (mul_le_mul_of_nonneg_right boundW nonx)

end NLARootTerminalNorm
end
