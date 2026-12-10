module

public import SpectralRegularisation.Implementation.RootBatchActualOrdinalLaneNextWork
public import SpectralRegularisation.Implementation.RootBatchActualTargetBracketCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open NLARootLocalStagePotential NLARootBatch.ReferencePrecision
theorem single_target_lane_clock (p:Parameters) (width:ℕ):
    ordinalBill p.n width (targetEnvelope p.n p.L)≤5800*p.L+95*width:=by
  have hl:=p.level_positive
  have cap:p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have one:1≤2^p.L:=Nat.one_le_two_pow
  have nl:p.n+1≤2^(p.L+1):=by rw [pow_succ];omega
  have nlog:=Nat.clog_le_of_le_pow nl
  have estimate:=observed_target_bracket_clock p
  unfold ordinalBill
  omega
theorem both_target_lanes_clock (p:Parameters) (m r s:ℕ):
    m*ordinalBill p.n r (targetEnvelope p.n p.L)+m*ordinalBill p.n s (targetEnvelope p.n p.L)+5≤
      m*(11600*p.L+95*(r+s))+5:=by
  have a:=Nat.mul_le_mul_left m (single_target_lane_clock p r)
  have b:=Nat.mul_le_mul_left m (single_target_lane_clock p s)
  calc
    _≤m*(5800*p.L+95*r)+m*(5800*p.L+95*s)+5:=by omega
    _=_:=by ring
end NLARootBatch.Packed
end
