module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureFamilyInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode

def sourceCellDegree {k:ℕ} (x:Fin k→ℂ) (h:ℕ) (I:GridKey):ℕ:=
  (Finset.univ.filter fun i:Fin k=>sourceKey (cellWidth h) (x i)=I).card
def occupiedDegree {k:ℕ} (x:Fin k→ℂ) (h:ℕ) (j:Fin k):ℕ:=by
  classical
  exact if FirstCellRank x h j then sourceCellDegree x h (sortedRankCell x h j) else 0
def featureRankPrice (k top r s volume:ℕ):ℕ:=volume*r*(14*s+11*Nat.clog 2 (k+1)+76)+134+
  11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1)

theorem cached_cell_count {n d p floor record top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m:ℕ→ℝ}
    (w:PublishedWindow p floor record top x h j R m):
    w.cols.length=sourceCellDegree x h (sortedRankCell x h j):=by
  classical
  have eq:w.cols.toFinset=Finset.univ.filter (fun i=>sourceKey (cellWidth h) (x i)=sortedRankCell x h j):=by
    ext i;simpa using w.colKeys i
  simpa [sourceCellDegree,←eq,List.toFinset_card_of_nodup w.uniqueC]

theorem cached_cell_count_le {k:ℕ} (x:Fin k→ℂ) (h:ℕ) (I:GridKey):sourceCellDegree x h I≤k:=by
  classical
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
end NLARootBatch.MomentGeometry
end
