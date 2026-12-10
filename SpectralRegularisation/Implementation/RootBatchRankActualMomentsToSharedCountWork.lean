module

public import SpectralRegularisation.Implementation.RootBatchPricedProtectedOriginalMomentsWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankCountPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchRankPencilAfterCompleteMeasurementWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.OccupiedGroups
 NLARootBatch.ReferenceTransport NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Log.Correction NLARootGeneralCandidate
 NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.Pairing NLARootBatch.ExactHead NLAResolventTrueVectors NLARootBatch.Gather

open NLARootBatch.ActualTrial NLARootBatch.Packed NLARootBatch.LaneGuard NLABalancedRecoveryStageSequence
open NLAFFTClientCauchyDenseCanonicalData
theorem before_stage_matrix {n G:ℕ}{s f:MachineState}{X:CMatrix n}
    (stored:StoredMatrix X 120001 s)(addr:f.indices 120001=s.indices 120001)(growth:s.indices 31≤f.indices 31)
    (before:s.indices 120001+2*n*n≤G)(pre:∀i,i<G → f.memory i=s.memory i) : StoredMatrix X 120001 f:=by
  constructor
  · rw [addr];exact stored.live.trans growth
  · rw [addr,←stored.words]
    apply NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ pre
    simpa only [Nat.mul_assoc] using before

theorem header_after_real_moments {s a b:MachineState}
    (i0:∀i∈persistentHeadPorts,a.indices i=s.indices i)
    (i1:∀i∈sourceAndDirectoryPorts,a.indices i=s.indices i ∧ a.registers i=s.registers i)
    (i2:∀i∈savedMomentPorts,b.indices i=a.indices i ∧ b.registers i=a.registers i):
    (∀i∈sourceAndDirectoryPorts,b.indices i=s.indices i ∧ b.registers i=s.registers i) ∧
    (∀i∈persistentHeadPorts,b.indices i=s.indices i) := by
  have H0:∀i∈sourceAndDirectoryPorts,i∈savedMomentPorts:=by decide +kernel
  have H1:∀i∈persistentHeadPorts,i∈savedMomentPorts:=by decide +kernel
  exact ⟨fun i hi=>⟨(i2 i (H0 i hi)).1.trans (i1 i hi).1,(i2 i (H0 i hi)).2.trans (i1 i hi).2⟩,
    fun i hi=>(i2 i (H1 i hi)).1.trans (i0 i hi)⟩

theorem count_after_snapshot {p:Parameters}{k B r l d F G width stageStart :ℕ}{s a:MachineState}
    {X W:CMatrix p.n}{v:Fin p.n→ℂ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}
    {lvl:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (book:LoggedReference p k B X W v s)(bases:BasesBeforeLog p.n B s)
    (logSpan:recordBase p.n B (k+1)≤stageStart)(up:s.indices 31≤a.indices 31)
    (pre:∀i,i<stageStart → a.memory i=s.memory i)(ports:∀i∈sourceAndDirectoryPorts,a.indices i=s.indices i ∧ a.registers i=s.registers i)
    (hports:∀i∈persistentHeadPorts,a.indices i=s.indices i)
    (actual:D.B=logMatrix X W v k B s.memory)(dx:D.X₀=X)(dw:D.W₀=W)(dv:D.eigenvals=v)
    (first:s.indices 130801=recordBase p.n B 1)(energy:s.indices 118000+2*(p.n*p.n)≤stageStart)
    (oldTop:stageStart≤s.indices 31)(rad:s.registers 106180=p.radius)(delta:s.registers 90000=p.delta)
    (head:HeadMemory D z pick lvl R d F G a)(call:CallSource D z a)
    (baseline:StoredMatrix (X*diagonal v*W) 120001 s)(baseSpan:s.indices 120001+2*p.n*p.n≤stageStart)
    (near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(inj:Function.Injective z)(source:RealMomentSource D z pick width a)
    (m:s.indices 107700=paperM p.n p.depth):
    let ready:MachineState:={a with pc:=0}
    LoggedReference p k B X W v a ∧ BasesBeforeLog p.n B a ∧ ExitSource (p:=p) D z pick lvl R d F G k B a ∧
    StoredPencilEntries p D X W B k a ∧ physicalE p.n a=physicalE p.n s ∧
    proxyMatrix (physicalE p.n a) (recordBase p.n B 1) k a.memory=proxyMatrix (physicalE p.n s) (recordBase p.n B 1) k s.memory ∧
    StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a ∧
    ∃t f score,execute fullRankMeasurement t ready=some f ∧ Halted fullRankMeasurement f ∧
      t≤2000*(p.n+1)*(width+1)^2+15*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+42+7*fullMeasurePorts.length ∧
      ExitSource (p:=p) D z pick lvl R d F G k B f ∧ StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 f ∧
      FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset f ∧
      proxyMatrix (physicalE p.n f) (recordBase p.n B 1) k f.memory=proxyMatrix (physicalE p.n a) (recordBase p.n B 1) k a.memory ∧
      f.indices 107710=a.indices 107710 ∧ f.indices 31=a.indices 31+136*p.n+8*width+4 ∧
      (∀i,i<a.indices 31→f.memory i=a.memory i) ∧ TargetCountWords D z pick width ready f score ∧
      (∀i∈fullMeasurePorts,f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  intro ready
  have small : ∀j∈sourceToAtlasPorts,j∈sourceAndDirectoryPorts := by decide +kernel
  obtain ⟨log,bas,exit,pencil,proxy,pr⟩:=rank_logic_after_measurement book bases logSpan up pre
    (fun i hi=>ports i (small _ hi)) hports actual dv first energy oldTop rad delta head call
  have b:=before_stage_matrix baseline (ports 120001 (by decide)).1 up baseSpan pre
  rw [←dx,←dw,←dv] at b
  have rb:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 ready:=⟨b.live,b.words⟩
  have re : ExitSource (p:=p) D z pick lvl R d F G k B ready :=
    ⟨head.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl),
     call.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl),exit.dimension,exit.count,exit.bankAddress,exit.records,
     exit.proxySpan,exit.level,exit.radius,exit.delta⟩
  have src:RealMomentSource D z pick width ready:=NLARootBatch.LocalTarget.moment_source_same_storage source rfl rfl rfl
  refine ⟨log,bas,exit,pencil,proxy,pr,b,?_⟩
  obtain ⟨t,f,score,run,stop,bill,ef,bf,fs,pr0,cap,front,old,tc,headers⟩:=measure_complete_rank_state (rfl:ready.pc=0) re rb near inj src ((ports 107700 (by decide)).1.trans m)
  exact ⟨t,f,score,run,stop,bill,ef,bf,fs,pr0,cap,front,old,tc,headers⟩
end NLARootBatch.ReferenceStarter
end
