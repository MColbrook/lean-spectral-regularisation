module

public import SpectralRegularisation.Implementation.RootBatchRankSourceSpatialPortGuardWork
public import SpectralRegularisation.Implementation.RootBatchGroupRefreshOriginalRangesWork
public import SpectralRegularisation.Implementation.RootBatchAllNodeSourcesAfterAcceptedLogWork
public import SpectralRegularisation.Implementation.RootBatchHeadMemorySmallFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy

open NLARootBatch.LaneGuard
def sourceAndDirectoryPorts:List ℕ:=[190520,190522,190523,187460,187461]++sourceToAtlasPorts
def sourcesForCompleteAtlas {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=protect (actualRankSources sch) sourceAndDirectoryPorts
theorem preserve_source_and_directory_ports {qm wm n r l d F G:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}
    (sch:NLAFixedRankMatrix.Scheme qm wm){lv:Fin n→ℕ}{R:Bool→CMatrix n}{a f:MachineState}{t:ℕ}
    (go:execute (actualRankSources sch) t {a with pc:=0}=some f)(halt:Halted (actualRankSources sch) f)
    (call:CallSource D z f)(h:HeadMemory D z pick lv R d F G f):
    ∃b,execute (sourcesForCompleteAtlas sch) (t+7*sourceAndDirectoryPorts.length) {a with pc:=0}=some b ∧
      Halted (sourcesForCompleteAtlas sch) b ∧ CallSource D z b ∧ HeadMemory D z pick lv R d F G b ∧
      b.memory=f.memory ∧ b.indices 31=f.indices 31 ∧ (∀i∈[140017,187480,187481],b.indices i=f.indices i) ∧
      ∀i∈sourceAndDirectoryPorts,b.indices i=a.indices i ∧ b.registers i=a.registers i:=by
  have sm(i:ℕ)(hi:i∈sourceAndDirectoryPorts):i<220000:=
    of_decide_eq_true (List.all_eq_true.mp (show sourceAndDirectoryPorts.all (fun k=>decide (k<220000))=true by decide) i hi)
  obtain ⟨b,run,hb,mem,ix,re⟩:=protect_many (s:=a) go halt sourceAndDirectoryPorts sm
  let data:=callSourcePorts++(headDataPorts++[31,140017,187480,187481])
  have unchanged(i:ℕ)(hi:i∈data):b.indices i=f.indices i:=by
    obtain ⟨limit,no⟩:=of_decide_eq_true (List.all_eq_true.mp (show data.all (fun k=>decide (k<220000 ∧ k∉sourceAndDirectoryPorts))=true by decide) i hi)
    exact (ix i limit).trans (if_neg no)
  have size:=unchanged 31 (by decide)
  have keep(i:ℕ)(hi:i∈sourceAndDirectoryPorts):b.indices i=a.indices i ∧ b.registers i=a.registers i:=
    ⟨(ix i (sm i hi)).trans (if_pos hi),(re i (sm i hi)).trans (if_pos hi)⟩
  refine ⟨b,run,hb,call.move (fun i hi=>unchanged i (List.mem_append.mpr (Or.inl hi))) size.ge (fun _ _=>congrFun mem _),
    h.move_data size.ge (fun _ _=>congrFun mem _) (fun i hi=>unchanged i (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hi))))),
    mem,size,?_,keep⟩
  intro i hi
  exact unchanged i (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hi)))))
end NLARootBatch.ReferenceStarter
end
