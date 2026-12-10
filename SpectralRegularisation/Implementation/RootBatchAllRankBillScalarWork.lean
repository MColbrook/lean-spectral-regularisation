module

public import SpectralRegularisation.Implementation.RootBatchPricedLoggedSourceWork

@[expose] public section
noncomputable section
namespace NLARootBatch.ReferenceStarter
open NLAResolventTrueVectors NLARootBatch.ReferencePrecision NLARootIndividualReference NLAIndividualReferenceSelector
open NLARootBatch.CandidateRootClock NLARootBatch.LocalTarget NLARootBatch.MomentGeometry NLARootLocalStagePotential
open NLAFFTClientBatchedCoreArbitraryLogScale NLAFFTClientScalarLogBounds
theorem log_six_at_measured_order (n L:ℕ)(n1:1≤n)(L1:1≤L)(logN:Nat.clog 2 (2*n)≤L):
    logSix n*(L:ℝ)≤11^6*(L:ℝ)^11:=by
  have pow:2*n≤2^L:=(Nat.le_pow_clog (by decide:1<2) _).trans (Nat.pow_le_pow_right (by decide) logN)
  have size:n+4≤2^(L+2):=by rw [pow_add];norm_num;omega
  have clog:=Nat.clog_le_of_le_pow size
  have B:logSize (n+2)≤11*L:=by change Nat.clog 2 (n+4)+8≤11*L;omega
  have re:(logSize (n+2):ℝ)≤11*(L:ℝ):=by exact_mod_cast B
  have Lp:(1:ℝ)≤L:=by exact_mod_cast L1
  unfold logSix
  calc (logSize (n+2):ℝ)^6*L≤(11*(L:ℝ))^6*(L:ℝ):=by gcongr
       _ = 11^6*(L:ℝ)^7:=by ring
       _ ≤ _:=by gcongr <;> norm_num

def measuredRankCoefficient (F c:ℕ)(head:ℝ)(constant:
    ℕ):ℝ:=4800*(lowPairPhaseConstant:ℝ)+candidatePhaseCoefficient F+11^6*head+
    8*(wholeMeasuredPhaseConstant (c+11):ℝ)+4*constant+7*(retainedGroupKeys.length+sourceAndDirectoryPorts.length:ℕ)+
    (7*savedMomentPorts.length+2:ℕ)
theorem measured_rank_scalar_bill (p:Parameters)(F c:ℕ)(head:ℝ)(hp:0≤head)(constant:ℕ):
    let X:=(p.n:ℝ)^(1+545/576:ℝ)
    rankSourceFee p F head + ((wholeMeasuredPhaseConstant (c+11):ℝ)*X*((p.L:ℝ)+1)^3+
         (constant:ℝ)*X*((p.L:ℝ)+1)^2+(7*savedMomentPorts.length+2:ℕ)) ≤
       measuredRankCoefficient F c head constant*X*(p.L:ℝ)^11:=by
  intro X
  have n1:1≤p.n:=by have:=p.order;omega
  have n1':(1:ℝ)≤p.n:=by exact_mod_cast n1
  have LL:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have X1:1≤X:=Real.one_le_rpow n1' (by norm_num)
  have log:=log_six_at_measured_order p.n p.L n1 p.level_positive (level_floors p).2.1
  have L0:0≤(p.L:ℝ):=by positivity
  have hL:(p.L:ℝ)+1≤2*p.L:=by linarith
  have Y3:((p.L:ℝ)+1)^3≤8*(p.L:ℝ)^11:=by
    calc _ ≤ (2*(p.L:ℝ))^3:=by gcongr
         _ = 8*(p.L:ℝ)^3:=by ring
         _ ≤ _:=by gcongr <;> norm_num
  have Y2:((p.L:ℝ)+1)^2≤4*(p.L:ℝ)^11:=by
    calc _ ≤ (2*(p.L:ℝ))^2:=by gcongr
         _ = 4*(p.L:ℝ)^2:=by ring
         _ ≤ _:=by gcongr <;> norm_num
  have unit:1≤X*(p.L:ℝ)^11:=one_le_mul_of_one_le_of_one_le X1 (one_le_pow₀ LL)
  have base:=mul_le_mul_of_nonneg_left Y3 (show 0≤600*(lowPairPhaseConstant:ℝ)*X by positivity)
  have atlas:=mul_le_mul_of_nonneg_left Y3 (show 0≤(wholeMeasuredPhaseConstant (c+11):ℝ)*X by positivity)
  have words:=mul_le_mul_of_nonneg_left Y2 (show 0≤(constant:ℝ)*X by positivity)
  have heads:=mul_le_mul_of_nonneg_left log (show 0≤head*X by positivity)
  let guard:ℝ:=7*(retainedGroupKeys.length+sourceAndDirectoryPorts.length:ℕ)+(7*savedMomentPorts.length+2:ℕ)
  have guards:=mul_le_mul_of_nonneg_left unit (show 0≤guard by dsimp [guard];positivity)
  dsimp only [guard] at guards
  dsimp only [measuredRankCoefficient,rankSourceFee]
  rw [show (p.n:ℝ)^(1+545/576:ℝ)=X from rfl]
  linarith only [base,atlas,words,heads,guards]
end NLARootBatch.ReferenceStarter
end
