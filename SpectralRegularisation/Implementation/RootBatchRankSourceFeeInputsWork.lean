module

public import SpectralRegularisation.Implementation.RootBatchCandidateRootUniformClockWork
public import SpectralRegularisation.Implementation.RootBatchUniformHeadPairPhaseClockWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWholePhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankTrueRootFeeWork
public import SpectralRegularisation.Implementation.RootBatchExecuteScoredRankWork
public import SpectralRegularisation.Implementation.RootBatchTrueCountPhaseClockWork

@[expose] public section
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
namespace NLARootBatch.ReferenceStarter
open NLARootBatch.RankStorage
theorem overhead_rank_source (u v c n k r l L G A pre : ℕ)(rk:r≤k+1)(lk:l≤k+1)(kn:k+1≤n)
 (pu:u≤10000*(n+1)*(k+2)^2+15)
 (pv:v≤12*n*(r+l)+64+8000013*n*(L+1)*(k+2)^2+7*G)
 (cp:c≤12*compactWords n r l+168)
 (fp:pre≤4096*(n+1)*(k+2)+15):
 u+v+pre+c+4+7*A≤600*(16000*(n+1)*(k+2)^2*(L+1)+1)+7*(G+A):=by
  let B:=(n+1)*(k+2)^2*(L+1)
  have nk:n*(k+1)≤B:=by
    calc n*(k+1) ≤ (n+1)*((k+2)*(k+2))*(L+1):=by
          calc n*(k+1) = n*((k+1)*1)*1:=by ring
               _ ≤ _:=by gcongr <;> omega
         _ = B:=by dsimp only [B];ring
  have Nk:(n+1)*(k+2)≤B:=by
    calc (n+1)*(k+2) = (n+1)*((k+2)*1)*1:=by ring
         _≤(n+1)*((k+2)*(k+2))*(L+1):=by gcongr <;> omega
         _=B:=by dsimp only [B];ring
  have sq:(n+1)*(k+2)^2≤B:=by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have nSq:n*(L+1)*(k+2)^2≤B:=by
    calc n*(L+1)*(k+2)^2 ≤(n+1)*(L+1)*(k+2)^2:=by gcongr <;> omega
         _=B:=by dsimp only [B];ring
  have compact:=compact_word_bound (n:=n) rk lk kn
  have uv:n*(r+l)≤2*(n*(k+1)):=by
    calc _≤n*((k+1)+(k+1)):=by gcongr
         _=_:=by ring
  rw [show 16000*(n+1)*(k+2)^2*(L+1)=16000*B by dsimp only [B];ring]
  rw [show 10000*(n+1)*(k+2)^2=10000*((n+1)*(k+2)^2) by ring] at pu
  rw [show 12*n*(r+l)=12*(n*(r+l)) by ring,show 8000013*n*(L+1)*(k+2)^2=8000013*(n*(L+1)*(k+2)^2) by ring] at pv
  rw [show 4096*(n+1)*(k+2)=4096*((n+1)*(k+2)) by ring] at fp
  rw [show 16*n*(k+1)=16*(n*(k+1)) by ring] at compact
  omega
end NLARootBatch.ReferenceStarter
end
