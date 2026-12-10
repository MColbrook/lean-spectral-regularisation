module

public import SpectralRegularisation.Implementation.RootBatchReferenceDynamicAtlasClaimWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
theorem observed_low_pair_budget (n L u r l:ℕ)(rr:r≤u+1)(lr:l≤u+1):
    observedLowPrice n L r+observedLowPrice n L l+1+7*lowGeometryPorts.length≤
      16000*(n+1)*(u+2)^2*(L+1):=by
  let S:=(n+1)*(u+2)^2*(L+1)
  have one:1≤(u+2)^2:=by nlinarith
  have nsmall:n≤n+1:=Nat.le_succ n
  have big:(n+1)*(u+2)^2≤S:=by dsimp only [S];exact Nat.le_mul_of_pos_right _ (by omega)
  have base:n+1≤(n+1)*(u+2)^2:=Nat.le_mul_of_pos_right _ one
  have sz:n≤S:=nsmall.trans (base.trans big)
  have budget:1≤S:=(by omega : 1≤n+1).trans (base.trans big)
  have nl:n*L≤S:=Nat.mul_le_mul (nsmall.trans base) (Nat.le_succ L)
  have rate(w:ℕ)(hw:w≤u+1):observedLowPrice n L w≤7142*S:=by
    have ws:w≤(u+2)^2:=by nlinarith
    have a:n*w≤S:=(Nat.mul_le_mul nsmall ws).trans big
    have b:(n+1)*(w+1)^2≤S:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega :w+1≤u+2) 2)).trans big
    unfold observedLowPrice
    rw [Nat.mul_assoc 23 n w,Nat.mul_assoc 4519 n L,Nat.mul_assoc 2400 (n+1) ((w+1)^2)]
    omega
  have a:=rate r rr
  have b:=rate l lr
  have ctl:1+7*lowGeometryPorts.length≤1000:=by decide +kernel
  change _≤16000*(n+1)*(u+2)^2*(L+1)
  rw [show 16000*(n+1)*(u+2)^2*(L+1)=16000*S by dsimp only [S];ring]
  omega
end NLARootBatch.LocalTarget
end
