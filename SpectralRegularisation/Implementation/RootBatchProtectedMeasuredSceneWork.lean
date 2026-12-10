module

public import SpectralRegularisation.Implementation.RootBatchMeasuredSceneTransportWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilIndexFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilRealFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignRetainOriginalCachesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLAResolventTrueVectors NLARootGeneralCandidate
def originalStepPorts:List ℕ:=retainedSigningPorts++heldPencilIndices++heldPencilReals
theorem original_ports_bounded {i:ℕ}(h:i∈originalStepPorts):i<220000:=by
  simp only [originalStepPorts,retainedSigningPorts,heldPencilIndices,heldPencilReals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  omega
theorem scene_ports_separate {i:ℕ}(h:i∈sceneOutputPorts):i<220000 ∧ i∉originalStepPorts:=by
  simp only [sceneOutputPorts,originalStepPorts,retainedSigningPorts,heldPencilIndices,heldPencilReals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega
def guardOriginal (body:Program):Program:=protect body originalStepPorts
structure OriginalPortFrame (a f:MachineState):Prop where
  src:∀ i,i∈retainedSigningPorts → f.indices i=a.indices i
  pencil:∀ i,i∈heldPencilIndices → f.indices i=a.indices i
  realWord:∀ i,i∈heldPencilReals → f.registers i=a.registers i
theorem protect_measured_scene {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n} {a b:MachineState} {t:ℕ} {body:Program}
    (pc:a.pc=0)(go:execute body t a=some b)(halt:Halted body b)(scene:SelectedPanelStartup D z pick ids a b):
    ∃ f,execute (guardOriginal body) (t+189) a=some f ∧ Halted (guardOriginal body) f ∧
      SelectedPanelStartup D z pick ids a f ∧ OriginalPortFrame a f ∧ f.memory=b.memory:=by
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  obtain ⟨f,ex,hf,mem,ix,reg⟩:=protect_many (s:=a) (by rwa [reset]) halt originalStepPorts (fun _ _=>original_ports_bounded ‹_›)
  rw [reset] at ex
  have carry:=scene.transport_final mem (fun j hj=>by
    obtain ⟨small,disjoint⟩:=scene_ports_separate hj
    simpa [disjoint] using ix j small)
  have oldI:(∀ k,k∈originalStepPorts → f.indices k=a.indices k):=fun k hk=>by simpa [hk] using ix k (original_ports_bounded hk)
  have oldR:(∀ k,k∈originalStepPorts → f.registers k=a.registers k):=fun k hk=>by simpa [hk] using reg k (original_ports_bounded hk)
  exact ⟨f,ex,hf,carry,⟨fun j hj=>oldI j (by simp [originalStepPorts,hj]),fun j hj=>oldI j (by simp [originalStepPorts,hj]),
    fun j hj=>oldR j (by simp [originalStepPorts,hj])⟩,mem⟩
end NLARootBatch.Packed
end
