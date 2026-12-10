module

public import SpectralRegularisation.Implementation.RootBatchSharedPhysicalRankMeasurementWork
public import SpectralRegularisation.Implementation.RootBatchContinuingLogHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
 NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
 NLARootLocalStagePotential NLARootBatch.ActualTrial NLARootBatch.Log.Nominal NLARootBatch.Log.Pack NLARootBatch.LaneGuard
open NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator
def keepSpatialPorts:List ℕ:=[194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017,194020]
def recurrentMeasurePorts:=iterationMeasurePorts++(continuingPorts.erase 31)++keepSpatialPorts
def measureRecurrentRank:=protect countedWithTargetNorms recurrentMeasurePorts
theorem measure_recurrent_rank_with_cache {p:Parameters}{r l d F G k bank width:ℕ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}
    {lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}{a:MachineState}(pc:a.pc=0)
    (src:ExitSource (p:=p) D z pick lv R d F G k bank a)(baseline:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a)
    (near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(inj:Function.Injective z)(raw:RealMomentSource D z pick width a)
    (allow:a.indices 107700=paperM p.n p.depth):
    ∃t f score,execute measureRecurrentRank t a=some f ∧ Halted measureRecurrentRank f ∧
      t≤2000*(p.n+1)*(width+1)^2+15*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+42+7*recurrentMeasurePorts.length ∧
      ExitSource (p:=p) D z pick lv R d F G k bank f ∧ StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 f ∧
      FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset f ∧
      proxyMatrix (physicalE p.n f) (recordBase p.n bank 1) k f.memory=proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory ∧
      f.indices 107710=a.indices 107710 ∧ f.indices 31=a.indices 31+136*p.n+8*width+4 ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧ TargetCountWords D z pick width a f score ∧
      (∀i∈recurrentMeasurePorts,f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  obtain ⟨u,b,score,run,hb,clock,w⟩:=execute_count_and_retain_target_norms near inj a pc raw
  have scores:=freeze_measured_scores w src.radius allow
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  have cap(i:ℕ)(hi:i∈exitMeasurePorts):i<220000:=by simp only [exitMeasurePorts,sharedHeadPorts,callSourcePorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  have oldSmall(i:ℕ)(hi:i∈iterationMeasurePorts):i<220000:=by
    simp only [iterationMeasurePorts,List.mem_append] at hi
    rcases hi with (hi|hi)|hi
    · exact cap i hi
    · exact original_ports_bounded hi
    · simp only [groupAndCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  have small(i:ℕ)(hi:i∈recurrentMeasurePorts):i<220000:=by
    rcases List.mem_append.mp hi with pair|hh
    · rcases List.mem_append.mp pair with ht|hc
      · exact oldSmall i ht
      · have hk: i∈continuingPorts:=List.mem_of_mem_erase hc
        simp only [continuingPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
        omega
    · simp only [keepSpatialPorts,List.mem_cons,List.not_mem_nil,or_false] at hh
      omega
  have sub(i:ℕ)(hi:i∈exitMeasurePorts):i∈recurrentMeasurePorts:=by simp only [recurrentMeasurePorts,iterationMeasurePorts,List.mem_append];tauto
  obtain ⟨f,ex,hf,mem,ix,re⟩:=protect_many (s:=a) (by rwa [reset]) hb recurrentMeasurePorts small
  rw [reset] at ex
  have pi(i:ℕ)(hi:i∈exitMeasurePorts):f.indices i=a.indices i:=by rw [ix i (cap i hi),if_pos (sub i hi)]
  have pr(i:ℕ)(hi:i∈exitMeasurePorts):f.registers i=a.registers i:=by rw [re i (cap i hi),if_pos (sub i hi)]
  have eq(i:ℕ)(small:i<220000)(hi:i∉recurrentMeasurePorts):f.indices i=b.indices i:=by rw [ix i small,if_neg hi]
  have ef:=eq 31 (by decide) (by decide)
  have top:=ef.trans w.front
  have growth:a.indices 31≤f.indices 31:=by omega
  have old:∀x,x<a.indices 31 → f.memory x=a.memory x:=fun x hx=>(congrFun mem x).trans (w.frame x hx)
  have hp(i:ℕ)(hi:i∈sharedHeadPorts):f.indices i=a.indices i:=pi i (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hi))))
  have cp(i:ℕ)(hi:i∈callSourcePorts):f.indices i=a.indices i:=pi i (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hi))))
  have proxy:=pi 118000 (by decide)
  have mat:physicalE p.n f=physicalE p.n a:=by
    unfold physicalE;rw [proxy];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ old (by simpa [Nat.mul_assoc] using src.proxySpan)
  have live:recordBase p.n (recordBase p.n bank 1) k≤a.indices 31:=by rw [record_shift];exact src.records
  have pm:=(prior_matrices_frame (physicalB p.n a) (physicalE p.n a) D.X₀ D.W₀ f.memory a.memory old live).2
  have fs:FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset f:=by
    apply scores.after_prefix ef.symm.le (fun x _=>congrFun mem x)
    · exact eq _ (by decide) (by decide)
    · exact eq _ (by decide) (by decide)
    · exact (pi _ (by decide)).trans w.cap.symm
    · rw [re _ (by decide),if_neg (show 114001∉recurrentMeasurePorts by decide)]
  have countWords:TargetCountWords D z pick width a f score:=by
    refine ⟨(eq _ (by decide) (by decide)).trans w.size,(eq _ (by decide) (by decide)).trans w.oldNodes,
      (eq _ (by decide) (by decide)).trans w.right,(eq _ (by decide) (by decide)).trans w.left,top,
      (eq _ (by decide) (by decide)).trans w.count,pi _ (by decide),?_,?_,old,?_,?_⟩
    · rw [eq 114011 (by decide) (by decide),ef];exact w.scoreLive
    · rw [re _ (by decide),if_neg (show 114001∉recurrentMeasurePorts by decide)];exact w.threshold
    · intro i;rw [eq 184207 (by decide) (by decide),eq 184208 (by decide) (by decide),mem];exact w.normWords i
    · intro i;rw [eq 114011 (by decide) (by decide),mem];exact w.scores i
  have saved(i:ℕ)(hi:i∈recurrentMeasurePorts):f.indices i=a.indices i ∧ f.registers i=a.registers i:=by
    simp only [ix i (small i hi),re i (small i hi),if_pos hi,and_self]
  refine ⟨_,_,score,ex,hf,by omega,⟨src.head.move growth old hp,src.call.move cp growth old,(pi _ (by decide)).trans src.dimension,
    (pi _ (by decide)).trans src.count,(pi _ (by decide)).trans src.bankAddress,src.records.trans growth,?_,(pi _ (by decide)).trans src.level,
    (pr _ (by decide)).trans src.radius,(pr _ (by decide)).trans src.delta⟩,stored_matrix_transfer baseline (pi _ (by decide)) growth old,
    fs,mat.symm ▸ pm,pi _ (by decide),top,old,countWords,saved⟩
  rw [proxy];exact src.proxySpan.trans growth
end NLARootBatch.Log.Correction
end
