module

public import SpectralRegularisation.Implementation.RootBatchTrueRankHistoryMemoryWork
public import SpectralRegularisation.Implementation.RootBatchRankPencilFromOriginalHistoryWork
public import SpectralRegularisation.Implementation.RootBatchRankExitSourceFromProtectedHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.OccupiedGroups
 NLARootBatch.ReferenceTransport NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Log.Correction NLARootGeneralCandidate
 NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.Pairing NLARootBatch.ExactHead NLAResolventTrueVectors NLARootBatch.Gather

theorem rank_logic_after_measurement {p : Parameters}{k G low r l d F bound : ℕ}{s f : MachineState}
    {X W : CMatrix p.n}{v : Fin p.n→ℂ}{D : SourceData p.n r l}{z : Fin p.n→ℂ}{pick : Selected D z}
    {lv : Fin p.n→ℕ}{R : Bool→CMatrix p.n}
    (book : LoggedReference p k G X W v s)(bases : BasesBeforeLog p.n G s)
    (logSpan : recordBase p.n G (k+1)≤low)(up : s.indices 31≤f.indices 31)
    (pre : ∀u,u<low → f.memory u=s.memory u)
    (ports : ∀i∈sourceToAtlasPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i)
    (hports : ∀i∈persistentHeadPorts,f.indices i=s.indices i)
    (actual : D.B=logMatrix X W v k G s.memory)(pole : D.eigenvals=v)
    (first : s.indices 130801=recordBase p.n G 1)(energy : s.indices 118000+2*(p.n*p.n)≤low)
    (lowOld : low≤s.indices 31)(rad : s.registers 106180=p.radius)(delta : s.registers 90000=p.delta)
    (head : HeadMemory D z pick lv R d F bound f)(call : CallSource D z f) :
    LoggedReference p k G X W v f ∧ BasesBeforeLog p.n G f ∧ ExitSource (p:=p) D z pick lv R d F bound k G f ∧
    StoredPencilEntries p D X W G k f ∧
    physicalE p.n f=physicalE p.n s ∧
    proxyMatrix (physicalE p.n f) (recordBase p.n G 1) k f.memory =
      proxyMatrix (physicalE p.n s) (recordBase p.n G 1) k s.memory := by
  have regs (i : ℕ)(hi : i∈growingReferencePorts) : f.indices i=s.indices i := by
    by_cases h : i∈persistentHeadPorts
    · exact hports _ h
    · have hset : ∀j∈growingReferencePorts,j∉persistentHeadPorts → j∈sourceToAtlasPorts := by decide +kernel
      exact (ports i (hset _ hi h)).1
  have bas : BasesBeforeLog p.n G f := ⟨by rw [regs 120002 (by decide)];exact bases.right,
    by rw [regs 120003 (by decide)];exact bases.left,by rw [regs 131141 (by decide)];exact bases.nodes⟩
  have proxy : physicalE p.n f=physicalE p.n s := by
    unfold physicalE;rw [(ports 118000 (by decide)).1]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ pre (by simpa only [Nat.mul_assoc] using energy)
  have old := prior_matrices_frame (physicalB p.n s) (physicalE p.n s) X W f.memory s.memory pre
    (by simpa only [record_shift] using logSpan : recordBase p.n (recordBase p.n G 1) k≤low)
  refine ⟨book.from_log_prefix bases logSpan up pre regs,bas,exit_source_from_rank book head call up (energy.trans lowOld) rad delta ports,
    pencil_from_rank_source D book bases actual pole first rad delta up ports (fun x hx=>pre x (hx.trans_le logSpan)),proxy,?_⟩
  rw [proxy];exact old.2
end NLARootBatch.ReferenceStarter
end
