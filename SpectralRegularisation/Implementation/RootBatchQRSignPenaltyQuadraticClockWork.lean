module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyReadSetupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyWidthWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupCacheClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Proxy
open NLARootLocalStagePotential NLARootBatch.ReferencePrecision
theorem observed_proxy_clock (p:Parameters):
    let a:=3*Nat.clog 2 (2*p.n*(1+p.L))+3*Nat.clog 2 (4*p.n)+3*penaltyBits p.n p.L+3*fieldBits p+3*p.n+65
    let b:=p.n*p.n*(7*fieldBits p+26)+4*p.n+p.n*(15*p.n+12)+36
    a+1+(b+1+b)≤5500*p.n^2*p.L:=by
  intro a b
  have nd:p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have lo : 1+p.L≤2^p.L:=by have:=Nat.lt_two_pow_self (n:=p.L);omega
  have ne : 1≤p.n:=by have:=p.order;omega
  have le : 1≤p.L:=p.level_positive
  have large : 2*p.n*(1+p.L)≤2^(p.L+p.L+1):=by
    rw [pow_succ,pow_add];have:=Nat.mul_le_mul nd lo;nlinarith
  have short : 4*p.n≤2^(p.L+2):=by rw [pow_add];norm_num;nlinarith
  have l₁:Nat.clog 2 (2*p.n*(1+p.L))≤p.L+p.L+1:=(Nat.clog_mono_right 2 large).trans_eq (Nat.clog_pow 2 _ (by decide))
  have l₂:Nat.clog 2 (4*p.n)≤p.L+2:=(Nat.clog_mono_right 2 short).trans_eq (Nat.clog_pow 2 _ (by decide))
  have cap:fieldBits p≤103+41*p.L:=by unfold fieldBits penaltyBits;omega
  have small:penaltyBits p.n p.L≤50+20*p.L:=by unfold penaltyBits;omega
  have p2:p.n≤p.n*p.n:=by simpa using Nat.mul_le_mul_left p.n ne
  have nl : 1≤p.n*p.n:=ne.trans p2
  have lq : p.L≤p.n*p.n*p.L:=by simpa using Nat.mul_le_mul_right p.L nl
  have nq : p.n*p.n≤p.n*p.n*p.L:=by simpa using Nat.mul_le_mul_left (p.n*p.n) le
  have fields:=Nat.mul_le_mul_left (p.n*p.n) cap
  dsimp [a,b]
  nlinarith only [l₁,l₂,cap,small,p2,nl,lq,nq,fields,p.order,le]
end NLARootBatch.Proxy
end
