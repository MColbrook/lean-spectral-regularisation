module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLowPairPriceWork
public import SpectralRegularisation.Implementation.RootBatchAtlasPhaseClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootPhaseParameters
def lowPairPhaseConstant : ℕ := 128001*9437184

theorem low_pair_phase_clock (n τ L h:ℕ) (n1:1≤n) (len:h≤phaseK n)
    (tauUpper:(τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)):
    ((16000*(n+1)*(h+2)^2*(L+1)+1:ℕ):ℝ) ≤
      (lowPairPhaseConstant:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^3:=by
  let B:=n*(phaseK n+1)^2*(τ+14)^5
  have b1:1≤B:=by dsimp only [B];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have aug:n*(phaseK n+1)^2≤B:=by
    have one:1≤(τ+14)^5:=Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa [B] using Nat.mul_le_mul_left (n*(phaseK n+1)^2) one
  have loggrow:L+1≤(L+1)^3:=by
    simpa using Nat.pow_le_pow_right (show 0<L+1 by omega) (show 1≤3 by decide)
  have crude:16000*(n+1)*(h+2)^2*(L+1)≤128000*(B*(L+1)^3):=by
    calc _ ≤16000*(2*n)*(2*(phaseK n+1))^2*(L+1):=by gcongr <;> omega
         _ =128000*((n*(phaseK n+1)^2)*(L+1)):=by ring
         _ ≤_:=by gcongr
  have full:1≤B*(L+1)^3:=Nat.one_le_iff_ne_zero.mpr (by positivity)
  have natBill:16000*(n+1)*(h+2)^2*(L+1)+1≤128001*(B*(L+1)^3):=by omega
  have realBill:((16000*(n+1)*(h+2)^2*(L+1)+1:ℕ):ℝ)≤128001*(((n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5)*((L:ℝ)+1)^3):=by
    dsimp only [B] at natBill;exact_mod_cast natBill
  have power:=moment_phase_power_balance n τ n1 tauUpper
  calc _ ≤_:=realBill
       _ ≤128001*((9437184*(n:ℝ)^(1+545/576:ℝ))*((L:ℝ)+1)^3):=by gcongr
       _ =_:=by dsimp only [lowPairPhaseConstant];push_cast;ring
end NLARootBatch.LocalTarget
end
