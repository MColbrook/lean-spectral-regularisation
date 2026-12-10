module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualRGroupStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.GroupDriver NLARootBatch.ReferenceTransport
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- Measured loop from the actual directory. All descriptors and their
packed R planes are readable simultaneously in the final RAM. -/
theorem install_all_occupied_r {n : ℕ} (levels : Fin n→ℕ) (left : Bool) (R : ℕ→ℕ→ℂ) (a : MachineState)
    (pc : a.pc=0) (count : a.indices 180012=groupCount levels) (ready : RDirectoryReady levels left R a) :
    let N:=groupCount levels
    let body:=constructOccupiedR left
    ∃ (times : List ℕ) (last : MachineState),
      let out:=countedExit body last
      times.length=N ∧ ExecutedGroups body (groupStart a) times last ∧
      execute (countedGroups body) (times.sum+2*N+4) a=some out ∧ Halted (countedGroups body) out ∧
      out.indices 181220=N ∧ out.indices 180012=N ∧
      RGroupState levels left R a N out ∧
      (∀ g : Fin N,cachedR levels R g (a.indices 183049) (out.indices 31) (a.indices (descriptorArenaPort left)) out.memory) ∧
      times.sum≤∑ j∈Finset.range N,actualRPrice levels j := by
  intro N body
  let I:=RGroupState levels left R a
  have start : I 0 a:=⟨ready,le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,fun _ h=>by omega⟩
  have ports:=group_counter_frame a
  have first:=start.same_data ports.1 ports.2.1 ports.2.2.1
  obtain ⟨times,last,length,path,head,result,run,halt,cost⟩:=execute_counted_groups body N I (actualRPrice levels)
    (actual_r_step levels left R a) a pc count first
  let out:=countedExit body last
  have final:=result.same_data (f:=out) rfl rfl (fun _ _ _=>rfl)
  exact ⟨times,last,length,path,run,halt,head.number,head.count,final,fun g=>final.prior g g.isLt,cost⟩
end NLARootBatch.TriangularPreparation
end
