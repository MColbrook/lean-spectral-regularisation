module

public import SpectralRegularisation.Implementation.RootBatchReferenceTargetOffsetRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPathPrepareWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLANaturalIndexCode NLABalancedRecoveryStageSequence
def levelCellArguments : List Assignment := [.literal 193218 1,.add 193216 193210 190345,
  .add 193217 193216 190302,.add 193217 193217 193218]
def readLevelCoordinates:Program:=[.read 190495 193216 1,.read 190496 193217 2,.halt]
def loadTargetLevel:=sequenceProgram (program levelCellArguments) readLevelCoordinates
theorem load_target_level {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(h T start:ℕ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 190490=k)(level:a.indices 190345=h)(maxDepth:a.indices 190302=T)
    (stride:a.indices 190492=levelStorageWords k)(startAt:a.indices 190491=start)
    (depth:a.indices 190425=Nat.clog 2 (k+1))(leaves:a.indices 190365=2^Nat.clog 2 (k+1))
    (radix:a.registers 190368=(2:ℝ)^h)(room:start+h*levelStorageWords k+levelStorageWords k≤a.indices 31)
    (stored:StoredSpatialLevel x h (start+h*levelStorageWords k) a.memory)
    (keyX:a.memory (a.indices 193210+h)=((sourceKey (cellWidth h) z).1:ℝ))
    (keyY:a.memory (a.indices 193210+(T+1)+h)=((sourceKey (cellWidth h) z).2:ℝ)):
    ∃ f,execute loadTargetLevel 7 a=some f ∧ Halted loadTargetLevel f ∧
      WindowReady x h start (sourceKey (cellWidth h) z) f ∧ f.memory=a.memory ∧
      (∀ i,i < 193216 ∨ 193218 < i → f.indices i=a.indices i) ∧ ∀ i,i≠190495 → i≠190496 → f.registers i=a.registers i:=by
  have init:=program_correct levelCellArguments a pc
  let c:MachineState:={run levelCellArguments a with pc:=0}
  have cfg:c.indices 193216=a.indices 193210+h ∧ c.indices 193217=a.indices 193210+(T+1)+h:=by
    simp [c,levelCellArguments,run,applyAssignment,destination,value,level,maxDepth, Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  have ci(i:ℕ)(ok:i < 193216 ∨ 193218 < i):c.indices i=a.indices i:=by
    apply run_index_outside levelCellArguments a i
    intro op member bad
    have miss:i∉levelCellArguments.map destination:=by simp [levelCellArguments,destination];omega
    exact miss (List.mem_map.mpr ⟨op,member,bad.symm⟩)
  generalize stateEq:c=d at cfg cm cr ci
  have dp:d.pc=0:=by rw [←stateEq]
  let f:MachineState:={d with pc:=2,registers:=Function.update (Function.update d.registers 190495 (d.memory (d.indices 193216))) 190496 (d.memory (d.indices 193217))}
  have copy:execute readLevelCoordinates 2 d=some f:=by simp [readLevelCoordinates,f,execute,step,dp]
  have halt:Halted readLevelCoordinates f:=rfl
  have copyC:execute readLevelCoordinates 2 c=some f:=by rw [stateEq];exact copy
  have kept(i:ℕ)(x:i≠190495)(y:i≠190496):f.registers i=a.registers i:=by simpa [f,Function.update_apply,x,y] using congrFun cr i
  have rw0:WindowReady x h start (sourceKey (cellWidth h) z) f:=
    ⟨(ci _ (by decide)).trans dim,(ci _ (by decide)).trans level,(ci _ (by decide)).trans stride,
     (ci _ (by decide)).trans startAt,(ci _ (by decide)).trans depth,(ci _ (by decide)).trans leaves,
     (kept _ (by decide) (by decide)).trans radix,by simp [f,cfg.1,cm,keyX],
     by simp [f,cfg.2,cm,keyY],by change _≤d.indices 31;rw [ci _ (by decide)];exact room,
     by change StoredSpatialLevel _ _ _ d.memory;rw [cm];exact stored⟩
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 copyC,halted_sequence _ _ _ halt,?_,cm,ci,kept⟩
  exact rw0.relocated _
end NLARootBatch.LocalTarget
end
