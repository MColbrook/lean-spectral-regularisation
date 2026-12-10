module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeDataWork
public import SpectralRegularisation.Implementation.RootTerminalCompactPlanWork
public import SpectralRegularisation.Implementation.RootBatchPendingLayoutWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsDataWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootTerminalCompact NLARootBatch.Log NLALocalIterationCandidateStatisticsData

def compactRescanEnd (q w n K depth:ℕ):ℕ:=
  finalEnd n (recordBase n (NLARootOldPoleInitialRuntime.arenaEnd q w n (compactEnd n)) (K+1)+4*(n*n))+5*n+depth

theorem compact_rescan_end_eq (q w n K depth:ℕ):
    compactRescanEnd q w n K depth=22*n^2+31*n+26+3*w*q^2+6*n*K+2*K+depth:=by
  unfold compactRescanEnd finalEnd pairingBase betaBase alphaBase transposeBase recordBase
    NLARootOldPoleInitialRuntime.arenaEnd compactEnd squareWords vectorWords
  ring

theorem staged_compact_rescan_bound {q w n K L depth entry G a raw:ℕ} (initial:entry=compactEnd n)
    (arena:G=NLARootOldPoleInitialRuntime.arenaEnd q w n entry) (logged:a=recordBase n G (K+1)+4*(n*n))
    (endAt:raw=finalEnd n a+5*n+depth) (paid:depth≤2048*n*L+2):
    raw≤(2200+3*w*q^2)*(n+1)^2*(K+1)*(L+1):=by
  have eq:raw=compactRescanEnd q w n K depth:=by rw [endAt,logged,arena,initial];rfl
  rw [eq,compact_rescan_end_eq]
  ring_nf at paid ⊢
  omega

theorem staged_compact_rescan_at_rank {q w n K L depth entry G a raw:ℕ} (initial:entry=compactEnd n)
    (arena:G=NLARootOldPoleInitialRuntime.arenaEnd q w n entry) (logged:a=recordBase n G (K+1)+4*(n*n))
    (endAt:raw=finalEnd n a+5*n+depth) (paid:depth≤2048*n*L+2) (rank:K≤n):
    raw≤(2200+3*w*q^2)*(n+1)^2*(L+1):=by
  have eq:raw=compactRescanEnd q w n K depth:=by rw [endAt,logged,arena,initial];rfl
  have mul:6*n*K≤6*n*n:=Nat.mul_le_mul_left _ rank
  rw [eq,compact_rescan_end_eq]
  ring_nf at paid mul ⊢
  omega
end NLARootBatch.LocalTarget
end
