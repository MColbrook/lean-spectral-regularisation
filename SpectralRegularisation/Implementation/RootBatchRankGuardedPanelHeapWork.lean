module

public import SpectralRegularisation.Implementation.RootBatchProtectedMeasuredSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLAResolventTrueVectors NLARootGeneralCandidate
theorem protect_scene_and_top_for_original_input {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n} {a b origin:MachineState} {t:ℕ} {body:Program}
    (pc:a.pc=0)(go:execute body t a=some b)(halt:Halted body b)(scene:SelectedPanelStartup D z pick ids origin b):
    ∃ f,execute (guardOriginal body) (t+189) a=some f ∧ Halted (guardOriginal body) f ∧
      SelectedPanelStartup D z pick ids origin f ∧ OriginalPortFrame a f ∧ f.memory=b.memory ∧ f.indices 177027=b.indices 177027:=by
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  obtain ⟨f,ex,hf,mem,ix,reg⟩:=protect_many (s:=a) (by rwa [reset]) halt originalStepPorts (fun _ _=>original_ports_bounded ‹_›)
  rw [reset] at ex
  have carry:=scene.transport_final mem (fun j hj=>by
    obtain ⟨small,disjoint⟩:=scene_ports_separate hj
    simpa [disjoint] using ix j small)
  have oldI:(∀ k,k∈originalStepPorts → f.indices k=a.indices k):=fun k hk=>by simpa [hk] using ix k (original_ports_bounded hk)
  have oldR:(∀ k,k∈originalStepPorts → f.registers k=a.registers k):=fun k hk=>by simpa [hk] using reg k (original_ports_bounded hk)
  exact ⟨f,ex,hf,carry,⟨fun j hj=>oldI j (by simp [originalStepPorts,hj]),fun j hj=>oldI j (by simp [originalStepPorts,hj]),
    fun j hj=>oldR j (by simp [originalStepPorts,hj])⟩,mem,by simpa only [if_neg (show 177027∉originalStepPorts by decide)] using ix 177027 (by decide)⟩
end NLARootBatch.Packed
end
