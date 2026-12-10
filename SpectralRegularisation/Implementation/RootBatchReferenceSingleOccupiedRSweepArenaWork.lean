module

public import SpectralRegularisation.Implementation.RootBatchReferenceInstallOccupiedRWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualRStepArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualRGroupStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.GroupDriver NLARootBatch.ReferenceTransport
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem install_all_occupied_r_with_arena {n : ℕ} (levels : Fin n→ℕ) (left : Bool) (R : ℕ→ℕ→ℂ) (a : MachineState)
    (pc : a.pc=0) (count : a.indices 180012=groupCount levels) (ready : RDirectoryReady levels left R a) :
    let N:=groupCount levels
    let body:=constructOccupiedR left
    ∃ (times : List ℕ) (last : MachineState),
      let out:=countedExit body last
      times.length=N ∧ ExecutedGroups body (groupStart a) times last ∧
      execute (countedGroups body) (times.sum+2*N+4) a=some out ∧ Halted (countedGroups body) out ∧
      out.indices 181220=N ∧ out.indices 180012=N ∧
      out.indices 31≤a.indices 31+N*(10*(n+1)^2) ∧ RGroupState levels left R a N out ∧
      (∀ g : Fin N,cachedR levels R g (a.indices 183049) (out.indices 31) (a.indices (descriptorArenaPort left)) out.memory) ∧
      times.sum≤∑ j∈Finset.range N,actualRPrice levels j := by
  intro N body
  let I:=fun j s=>RGroupState levels left R a j s ∧ s.indices 31≤a.indices 31+j*(10*(n+1)^2)
  have start : RGroupState levels left R a 0 a:=⟨ready,le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,fun _ h=>by omega⟩
  have ports:=group_counter_frame a
  have first : I 0 (groupStart a):=⟨start.same_data ports.1 ports.2.1 ports.2.2.1,by simp [NLARootBatch.GroupDriver.groupStart,NLARootBatch.GroupDriver.groupSetup,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,NLANaturalIndexCode.destination,NLANaturalIndexCode.value]⟩
  obtain ⟨times,last,length,path,head,result,run,halt,cost⟩:=execute_counted_groups body N I (actualRPrice levels)
    (actual_r_step_with_arena levels left R a) a pc count first
  let out:=countedExit body last
  have final:=result.1.same_data (f:=out) rfl rfl (fun _ _ _=>rfl)
  exact ⟨times,last,length,path,run,halt,head.number,head.count,result.2,final,fun g=>final.prior g g.isLt,cost⟩
end NLARootBatch.TriangularPreparation
end
