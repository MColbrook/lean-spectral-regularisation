module

public import SpectralRegularisation.Implementation.RootTerminalRescanEnergyWork
public import SpectralRegularisation.Implementation.RootTerminalEnergyWindowWork
public import SpectralRegularisation.Implementation.RootTerminalRescanArgmaxWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootIndividualReference NLAIndividualCoordinateAdjustment
open scoped BigOperators Matrix.Norms.L2Operator

theorem recurrent_energy_window {n : ℕ} (a : MachineState) (inv : physicalW n a*physicalX n a=1) (i : Fin n) :
    ∃ b : ℕ,
      0<rowNormSq n a i ∧ rowNormSq n a i≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*rowNormSq n a i ∧
      0<columnNormSq n a i ∧ columnNormSq n a i≤(4:ℝ)^b ∧ 1≤(4:ℝ)^b*columnNormSq n a i := by
  let w:=rowNormSq n a i
  let x:=columnNormSq n a i
  have hw : 0≤w:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hx : 0≤x:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have lower:=one_le_basisProjector_norm (physicalX n a) (physicalW n a) inv i
  rw [projector_sqrt_norm] at lower
  change 1≤Real.sqrt w*Real.sqrt x at lower
  have prod : (1:ℝ)≤w*x:=by
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lower 2
    simpa only [one_pow,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hx] using sq
  obtain ⟨b,hb⟩:=pow_unbounded_of_one_lt (max w x) (by norm_num : (1:ℝ)<4)
  have wu:=((le_max_left w x).trans hb.le)
  have xu:=((le_max_right w x).trans hb.le)
  have wpos : 0<w:=lt_of_le_of_ne hw (by intro eq;rw [←eq,zero_mul] at prod;norm_num at prod)
  have xpos : 0<x:=lt_of_le_of_ne hx (by intro eq;rw [←eq,mul_zero] at prod;norm_num at prod)
  refine ⟨b,wpos,wu,?_,xpos,xu,?_⟩
  · exact prod.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left xu hw)
  · exact prod.trans (mul_le_mul_of_nonneg_right wu hx)
end NLARootTerminalContinuation
end
