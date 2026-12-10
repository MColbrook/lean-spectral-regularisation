module

public import SpectralRegularisation.Implementation.RootTerminalRescanWindowWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootColumnScaleBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootIndividualReference NLAIndividualCoordinateAdjustment NLAMatrixVectorNormBridge
open scoped BigOperators Matrix.Norms.L2Operator

def recurringBits (p : Parameters) := (256*p.n*p.L)^8*(32*p.n)+1
structure InstalledNorms (p : Parameters) (a : MachineState) : Prop where
  columns : ∀ i : Fin p.n, (8/9:ℝ)≤‖columnMatrix (physicalX p.n a) i‖ ∧ ‖columnMatrix (physicalX p.n a) i‖≤1
  inverse : ‖physicalW p.n a‖≤2*(H p)^(32*p.n)

theorem recurrent_fixed_window (p : Parameters) (a : MachineState) (norms : InstalledNorms p a)
    (inv : physicalW p.n a*physicalX p.n a=1) (i : Fin p.n) :
    let b:=recurringBits p
    0<rowNormSq p.n a i ∧ rowNormSq p.n a i≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*rowNormSq p.n a i ∧
    0<columnNormSq p.n a i ∧ columnNormSq p.n a i≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*columnNormSq p.n a i := by
  intro b
  let w:=rowNormSq p.n a i
  let x:=columnNormSq p.n a i
  let M:=(2:ℝ)^b
  have eqM : 2*(H p)^(32*p.n)=M:=by
    let k := (256*p.n*p.L)^8
    change 2*((2:ℝ)^k)^(32*p.n)=2^(k*(32*p.n)+1)
    calc
      _ = ((2:ℝ)^k)^(32*p.n)*2 := mul_comm _ _
      _ = 2^(k*(32*p.n))*2 := by rw [pow_mul (2:ℝ) k (32*p.n)]
      _ = _ := (pow_succ (2:ℝ) (k*(32*p.n))).symm
  have m1 : 1≤M:=one_le_pow₀ (by norm_num)
  have wup:=(NLARootColumnScaleBounds.row_norm_le (physicalW p.n a) i).trans (norms.inverse.trans_eq eqM)
  have xup:=(norms.columns i).2.trans m1
  rw [column_operator_norm_eq_euclidean] at xup
  have four : (4:ℝ)^b=M^2:=by dsimp only [M];rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have wu : w≤(4:ℝ)^b:=by
    rw [four]
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,Complex.normSq_eq_norm_sq,rowNormSq,w] using
      pow_le_pow_left₀ (norm_nonneg _) wup 2
  have xu : x≤(4:ℝ)^b:=by
    rw [four]
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,Complex.normSq_eq_norm_sq,columnMatrix,columnNormSq,x] using
      pow_le_pow_left₀ (norm_nonneg _) xup 2
  have hw : 0≤w:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hx : 0≤x:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have lower:=one_le_basisProjector_norm (physicalX p.n a) (physicalW p.n a) inv i
  rw [projector_sqrt_norm] at lower
  change 1≤Real.sqrt w*Real.sqrt x at lower
  have prod : (1:ℝ)≤w*x:=by
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lower 2
    simpa only [one_pow,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hx] using sq
  have wpos : 0<w:=lt_of_le_of_ne hw (by intro eq;rw [←eq,zero_mul] at prod;norm_num at prod)
  have xpos : 0<x:=lt_of_le_of_ne hx (by intro eq;rw [←eq,mul_zero] at prod;norm_num at prod)
  exact ⟨wpos,wu,prod.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left xu hw),xpos,xu,
    prod.trans (mul_le_mul_of_nonneg_right wu hx)⟩
end NLARootTerminalContinuation
end
