module

public import SpectralRegularisation.Implementation.RootBatchAtlasPhaseClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootPhaseParameters

def localTargetPhaseConstant : ℕ := 2029*4000000000000*9437184

/-- The literal common-rank local feature width, including its constant
coordinate, with the original integer Taylor depth. -/
theorem original_local_feature_width_bound (n τ L w : ℕ)
    (width : w≤phaseK n+1) (logN : Nat.clog 2 (2*n)≤L) :
    1681*((τ+14)+1)*w*taylorDepth τ n+1≤
      2000000*(phaseK n+1)*(τ+14)^2*(L+1) := by
  have degree:taylorDepth τ n+1≤512*(τ+14)*(L+1):=by
    unfold taylorDepth
    calc
      _ ≤128*(τ+L+20)+1:=by gcongr
      _ ≤_:=by ring_nf;omega
  have positive:1≤(phaseK n+1)*(τ+14)^2*(L+1):=by
    apply Nat.succ_le_of_lt
    positivity
  have levels:(τ+14)+1≤2*(τ+14):=by omega
  calc
    _ ≤1681*(2*(τ+14))*(phaseK n+1)*(512*(τ+14)*(L+1))+1:=by
      gcongr
      omega
    _ ≤_:=by ring_nf at positive ⊢;omega

/-- Charge the complete measured all-target loop using its actual common
width. The atlas and source-production calls have their own separate bills. -/
theorem original_local_targets_phase_clock (n τ L w : ℕ) (n1 : 1≤n)
    (width : w≤phaseK n+1) (logN : Nat.clog 2 (2*n)≤L)
    (tauUpper : (τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)) :
    (2029*n*(1681*((τ+14)+1)*w*taylorDepth τ n+1)^2:ℝ)≤
      (localTargetPhaseConstant:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^2 := by
  let m:=1681*((τ+14)+1)*w*taylorDepth τ n+1
  have bound:m≤2000000*(phaseK n+1)*(τ+14)^2*(L+1):=
    original_local_feature_width_bound n τ L w width logN
  have top:(τ+14)^4≤(τ+14)^5:=Nat.pow_le_pow_right (by omega) (by decide)
  have natBill:2029*n*m^2≤
      (2029*4000000000000)*(n*(phaseK n+1)^2*(τ+14)^5)*(L+1)^2:=by
    calc
      _ ≤2029*n*(2000000*(phaseK n+1)*(τ+14)^2*(L+1))^2:=by gcongr
      _ =(2029*4000000000000)*(n*(phaseK n+1)^2*(τ+14)^4)*(L+1)^2:=by ring
      _ ≤_:=by gcongr
  have realBill:(2029*n*m^2:ℝ)≤
      ((2029*4000000000000:ℕ):ℝ)*((n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5)*((L:ℝ)+1)^2:=by
    exact_mod_cast natBill
  have power:=moment_phase_power_balance n τ n1 tauUpper
  have priced:(2029*n*m^2:ℝ)≤
      (localTargetPhaseConstant:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^2:=by
    calc
      _ ≤((2029*4000000000000:ℕ):ℝ)*((n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5)*((L:ℝ)+1)^2:=realBill
      _ ≤((2029*4000000000000:ℕ):ℝ)*(9437184*(n:ℝ)^(1+545/576:ℝ))*((L:ℝ)+1)^2:=by gcongr
      _ =_:=by dsimp only [localTargetPhaseConstant];push_cast <;>ring
  simpa [m] using priced
#print axioms original_local_feature_width_bound
#print axioms original_local_targets_phase_clock
end NLARootBatch.MomentGeometry
end
