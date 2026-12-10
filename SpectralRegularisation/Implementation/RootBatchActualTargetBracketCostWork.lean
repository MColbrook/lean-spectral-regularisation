module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetEnvelopeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open NLARootLocalStagePotential NLARootBatch.ReferencePrecision
theorem observed_target_bracket_clock (p:Parameters):
    56*(Nat.clog 2 (targetEnvelope p.n p.L*(8*p.n)+8)+1)≤5600*p.L:=by
  have nl:p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have L:p.L≤2^p.L:=Nat.le_of_lt (Nat.lt_two_pow_self (n:=p.L))
  have tmp:256*p.n*p.L≤2^(8+p.L+p.L):=by
    rw [pow_add,pow_add];norm_num; have a:=Nat.mul_le_mul nl L;nlinarith
  have H:targetEnvelope p.n p.L≤2^((8+p.L+p.L)*8):=by
    rw [pow_mul];exact Nat.pow_le_pow_left tmp 8
  have x:8*p.n≤2^(3+p.L):=by rw [pow_add];norm_num;omega
  have h:=Nat.mul_le_mul H x
  rw [←pow_add] at h
  let e:=(8+p.L+p.L)*8+(3+p.L)
  have eight:8≤2^e:=by
    have m:3≤e:=by unfold e;omega
    exact (by decide:8≤2^3).trans (Nat.pow_le_pow_right (by decide) m)
  have cap:targetEnvelope p.n p.L*(8*p.n)+8≤2^(e+1):=by rw [pow_succ];change _≤2^e at h;omega
  have count:=Nat.clog_le_of_le_pow cap
  have pos:=p.level_positive
  unfold e at count
  omega
end NLARootBatch.Packed
end
