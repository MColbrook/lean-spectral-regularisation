module

public import SpectralRegularisation.Implementation.RootBatchReferenceExactPublishedAtlasBaseWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction
def atlasWorkUnits (T k q:ℕ):ℕ:=(T+1)*(k+1)*(q+1)
def trimmedAtlasEnd (B T k q:ℕ):ℕ:=
  pairScheduleEnd (productSlabEnd (B+featureSlabSize T k q) k q (T+1)) T k+2*((T+1)*k*q+k+1)^2
theorem trimmed_atlas_end_bound (B T k q:ℕ):
    let M:=atlasWorkUnits T k q
    let P:=productSlabEnd (B+featureSlabSize T k q) k q (T+1)
    P≤trimmedAtlasEnd B T k q ∧ trimmedAtlasEnd B T k q≤B+26*M^2:=by
  intro M P
  have one:1≤T+1:=by omega
  have ok:1≤k+1:=by omega
  have oq:1≤q+1:=by omega
  have wk:(T+1)*k≤(T+1)*(k+1):=Nat.mul_le_mul_left _ (Nat.le_succ k)
  have kp:k+1≤(T+1)*(k+1):=by simpa using Nat.mul_le_mul_right (k+1) one
  have kq:1≤(T+1)*(k+1):=ok.trans kp
  have lq:(T+1)*(k+1)≤M:=by simpa [M,atlasWorkUnits] using Nat.mul_le_mul_left ((T+1)*(k+1)) oq
  have w:(T+1)*k*q≤M:=Nat.mul_le_mul wk (Nat.le_succ q)
  have Ks:k+1≤M:=kp.trans lq
  have K:k≤M:=(Nat.le_succ k).trans Ks
  have Q:q≤M:=(Nat.le_succ q).trans (by simpa [M,atlasWorkUnits] using Nat.mul_le_mul_right (q+1) kq)
  have LK:(T+1)*k≤M:=wk.trans lq
  have f:(T+1)*k*k*q≤M*M:=by rw [show (T+1)*k*k*q=((T+1)*k*q)*k by ring];exact Nat.mul_le_mul w K
  have prod:((T+1)*k*q)*(2*q+12*k)≤M*(14*M):=Nat.mul_le_mul w (by omega)
  have ss:(T+1)*k*((T+1)*k)≤M*M:=Nat.mul_le_mul LK LK
  have D:(T+1)*k*q+k+1≤2*M:=by omega
  have sq:((T+1)*k*q+k+1)^2≤(2*M)^2:=Nat.pow_le_pow_left D 2
  constructor
  · unfold trimmedAtlasEnd pairScheduleEnd;dsimp only [P];omega
  · unfold trimmedAtlasEnd pairScheduleEnd productSlabEnd featureSlabSize productSlotSize
    rw [show M*(14*M)=14*(M*M) by ring] at prod
    rw [show (2*M)^2=4*(M*M) by ring] at sq
    rw [pow_two M];omega
end NLARootBatch.MomentGeometry
end
