module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredRescanWorkspaceWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredRescanLogWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootTerminalCompact NLARootBatch.Log NLALocalIterationCandidateStatisticsData

theorem staged_signed_frontier_digits {q w n K L depth entry G a raw final A:ℕ} (initial:entry=compactEnd n)
    (arena:G=NLARootOldPoleInitialRuntime.arenaEnd q w n entry) (logged:a=recordBase n G (K+1)+4*(n*n))
    (endAt:raw=finalEnd n a+5*n+depth) (paid:depth≤2048*n*L+2) (rank:K≤n)
    (n1:1≤n) (logN:Nat.clog 2 (2*n)≤L) (post:final≤raw+A*(n+1)^3):
    Nat.clog 2 (final+1)≤(Nat.clog 2 (2*(2200+3*w*q^2)+A+1)+3)*(L+1):=
  post_rescan_frontier_log (2200+3*w*q^2) A n L raw final n1 logN
    (staged_compact_rescan_at_rank initial arena logged endAt paid rank) post
end NLARootBatch.LocalTarget
end
