module

public import SpectralRegularisation.Implementation.RootTerminalStaticFactorsWork
public import SpectralRegularisation.Implementation.RootTerminalCompactRootChargeWork
public import SpectralRegularisation.Implementation.TaylorTranslationRuntimeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
  NLARootGeneralGenerator NLAFFTClientReferencePencilLog NLAFFTClientScalarLogBounds
  NLAFFTClientReferenceScalarLog NLAFFTClientBatchedCoreArbitraryLogScale

def interpolationCoefficient : ℕ := 8*NLAFFTClientReferencePencilLog.interpolationConstant*10^5+3840
def rootFixedCoefficient : ℝ :=
  (interpolationCoefficient:ℝ)+NLATaylorTranslationRuntime.translationConstant 1+302

theorem rank_one_interpolation (p : Parameters) : interpolationBound p.n 1≤ interpolationCoefficient*(p.n+1)*p.L^5 := by
  have l:=terminal_log_size p
  have l5 : 1≤p.L^5:=Nat.one_le_pow _ _ p.level_positive
  have np : p.n+1≤(p.n+1)*p.L^5:=Nat.le_mul_of_pos_right _ l5
  have nd : p.n+2≤2*(p.n+1):=by omega
  have wt : degreeWeight p.n≤2*(p.n+1)*(10*p.L)^5:=
    Nat.mul_le_mul nd (Nat.pow_le_pow_left l 5)
  have w:=Nat.mul_le_mul_left (4*NLAFFTClientReferencePencilLog.interpolationConstant) wt
  unfold interpolationBound interpolationCoefficient
  nlinarith only [w,np]

theorem radix_two_preparation (n : ℕ) : (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)≤
    (NLATaylorTranslationRuntime.translationConstant 1+129)*((n:ℝ)+1)^2 := by
  have h : (NLATaylorTranslationExecution.clock 2 n:ℝ)≤NLATaylorTranslationRuntime.translationConstant 1*((n:ℝ)+1)^2:=by
    simpa only [pow_one,Nat.cast_one,inv_one,one_add_one_eq_two,Real.rpow_two,Nat.cast_add] using
      NLATaylorTranslationRuntime.clock_le_real_power 1 n (by decide)
  have lg : Nat.clog 2 (n+1)≤n+1:=Nat.clog_le_of_le_pow (NLARootRecursionSize.pow_two_dominates (n+1))
  have lr : (Nat.clog 2 (n+1):ℝ)≤(n:ℝ)+1:=by exact_mod_cast lg
  have nr:=Nat.cast_nonneg (α:=ℝ) n
  unfold NLARootCirclePreparationExecution.preparationClock
  push_cast
  nlinarith only [lr,h,nr,sq_nonneg (n:ℝ)]

theorem terminal_root_fixed (p : Parameters) : rootFixed p.n≤rootFixedCoefficient*((p.n:ℝ)+1)^2*(p.L:ℝ)^5 := by
  have iw:=(Nat.cast_le (α:=ℝ)).2 (rank_one_interpolation p)
  push_cast at iw
  have prep:=radix_two_preparation p.n
  let n:=(p.n:ℝ)+1
  let L:=(p.L:ℝ)^5
  have nn : 1≤n:=by dsimp only [n];have:=Nat.cast_nonneg (α:=ℝ) p.n;linarith
  have gg : 1≤L:=by dsimp only [L];exact_mod_cast (Nat.one_le_pow 5 p.L p.level_positive)
  have one : 1≤n^2*L:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ nn) gg
  have larger : n≤n^2*L:=by
    calc
      n ≤ n^2 := by nlinarith only [sq_nonneg (n-1),nn]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) gg
  have N2 : n^2≤n^2*L:=le_mul_of_one_le_right (sq_nonneg _) gg
  have N1 : n*L≤n^2*L:=mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (n-1),nn]) (by linarith)
  have b:=mul_le_mul_of_nonneg_left N1 (Nat.cast_nonneg (α:=ℝ) interpolationCoefficient)
  have tc:=NLATaylorTranslationRuntime.translationConstant_positive 1
  have c:=mul_le_mul_of_nonneg_left N2 (show 0≤NLATaylorTranslationRuntime.translationConstant 1+129 by linarith)
  dsimp only [n,L] at one larger N2 N1 b c
  unfold rootFixed rootFixedCoefficient
  nlinarith only [iw,prep,one,larger,b,c]

#print axioms rank_one_interpolation
#print axioms radix_two_preparation
#print axioms terminal_root_fixed
end NLARootTerminalClock
end
