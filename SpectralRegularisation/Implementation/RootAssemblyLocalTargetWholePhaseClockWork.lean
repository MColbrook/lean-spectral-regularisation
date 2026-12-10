module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetReducedPhaseBillWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPhysicalWorkspaceDigitsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLeftAtlasAddressWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLowPhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchAtlasAddressLogBoundsWork
public import SpectralRegularisation.Implementation.RootBatchLocalTargetsPhaseClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootPhaseParameters
def wholeMeasuredPhaseConstant (c:ℕ):ℕ:=
  lowPairPhaseConstant+2*atlasPhaseConstant (c+81+77)+3*localTargetPhaseConstant

theorem whole_measured_phase_clock (n k r l L h B c:ℕ) (n1:1≤n) (kn:k≤n)
    (rankN:max r l≤n) (rankK:max r l≤phaseK n+1) (len:h≤phaseK n)
    (logN:Nat.clog 2 (2*n)≤L) (baseLog:Nat.clog 2 (B+1)≤c*(L+1))
    (tauUpper:(spatialCutoff n:ℝ)≤2*(n:ℝ)^(23/192:ℝ)):
    let τ:=spatialCutoff n
    let T:=τ+14
    let s:=taylorDepth τ n
    let prec:=momentPrecision τ n
    ((16000*(n+1)*(h+2)^2*(L+1)+1+measuredSourceClock T n k prec s r l (B+400*(n+1)^2):ℕ):ℝ) ≤
      (wholeMeasuredPhaseConstant c:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^3:=by
  intro τ T s prec
  let M:=max r l
  let m:=queryWidth T M s
  let b₀:=B+400*(n+1)^2
  let b₁:=b₀+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m
  have rd:r≤M:=Nat.le_max_left _ _
  have ld:l≤M:=Nat.le_max_right _ _
  have log₁:Nat.clog 2 (b₁+1)≤(c+81)*(L+1):=
    (second_atlas_address_digits B n k T s r l kn).trans (physical_workspace_digits B n M L c rankN logN baseLog)
  have mono:b₀+1≤b₁+1:=by dsimp only [b₁];omega
  have log₀:Nat.clog 2 (b₀+1)≤(c+81)*(L+1):=(Nat.clog_mono_right 2 mono).trans log₁
  have aR:=complete_original_atlas_phase_clock n k r b₀ L (c+81) n1 kn
     (rd.trans rankK) (by omega) logN log₀ tauUpper
  have aL:=complete_original_atlas_phase_clock n k l b₁ L (c+81) n1 kn
     (ld.trans rankK) (by omega) logN log₁ tauUpper
  let X:ℝ:=(n:ℝ)^(1+545/576:ℝ)
  let Y:ℝ:=(L:ℝ)+1
  change (completeAtlasClock T n k r s b₀ prec:ℝ)≤(atlasPhaseConstant (c+81+77):ℝ)*X*Y^3 at aR
  change (completeAtlasClock T n k l s b₁ prec:ℝ)≤(atlasPhaseConstant (c+81+77):ℝ)*X*Y^3 at aL
  have mw:m=1681*((τ+14)+1)*M*taylorDepth τ n+1:=by dsimp only [m,T,s,queryWidth];ring
  have localRate:(2029*(n:ℝ)*m^2)≤(localTargetPhaseConstant:ℝ)*X*Y^2:=by
    rw [mw];push_cast;exact original_local_targets_phase_clock n τ L M n1 rankK logN tauUpper
  have y23:Y^2≤Y^3:=by dsimp only [Y];nlinarith only [sq_nonneg (L:ℝ),show 0≤(L:ℝ)^3 by positivity,show 0≤(L:ℝ) by positivity]
  have targetRate:(2029*(n:ℝ)*m^2)≤(localTargetPhaseConstant:ℝ)*X*Y^3:=by
    apply localRate.trans;gcongr
  have low:=low_pair_phase_clock n τ L h n1 len tauUpper
  change ((16000*(n+1)*(h+2)^2*(L+1)+1:ℕ):ℝ)≤(lowPairPhaseConstant:ℝ)*X*Y^3 at low
  have priced:=measured_source_clock_reduced T n k prec s r l b₀ n1
  have measured:(measuredSourceClock T n k prec s r l b₀:ℝ)≤
      (completeAtlasClock T n k r s b₀ prec:ℝ)+(completeAtlasClock T n k l s b₁ prec:ℝ)+3*(2029*(n:ℝ)*m^2):=by
    exact_mod_cast priced
  calc _ = ((16000*(n+1)*(h+2)^2*(L+1)+1:ℕ):ℝ)+(measuredSourceClock T n k prec s r l b₀:ℝ):=by rw [Nat.cast_add]
       _ ≤ (lowPairPhaseConstant:ℝ)*X*Y^3+((atlasPhaseConstant (c+81+77):ℝ)*X*Y^3+(atlasPhaseConstant (c+81+77):ℝ)*X*Y^3+3*((localTargetPhaseConstant:ℝ)*X*Y^3)):=by linarith
       _ = _:=by dsimp only [wholeMeasuredPhaseConstant];push_cast;ring
end NLARootBatch.LocalTarget
end
