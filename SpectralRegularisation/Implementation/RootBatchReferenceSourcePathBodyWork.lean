module

public import SpectralRegularisation.Implementation.RootBatchReferencePointPathsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def readPointArgs:Program:=[
  .indexLiteral 190335 0 1,.indexAdd 190332 181220 190335 2,.indexAdd 190333 180012 190335 3,
  .indexAdd 190334 181220 181220 4,.indexAdd 190334 190330 190334 5,.read 190300 190334 6,
  .indexLiteral 190335 1 7,.indexAdd 190334 190334 190335 8,.read 190320 190334 9,.halt]

def pointRead (a:MachineState):MachineState:=
  let e:=a.indices 190330+2*a.indices 181220
  let ix1:=Function.update a.indices 190335 0
  let ix2:=Function.update (Function.update ix1 190332 (a.indices 181220)) 190333 (a.indices 180012)
  let ix3:=Function.update (Function.update ix2 190334 (a.indices 181220+a.indices 181220)) 190334 e
  {a with
    pc:=9
    indices:=Function.update (Function.update ix3 190335 1) 190334 (e+1)
    registers:=Function.update (Function.update a.registers 190300 (a.memory e)) 190320 (a.memory (e+1))}

theorem read_point_args (a:MachineState) (pc:a.pc=0):
    execute readPointArgs 9 a=some (pointRead a) ∧ Halted readPointArgs (pointRead a):=by
  constructor
  · simp [execute,step,readPointArgs,pointRead,pc,two_mul,Function.update_apply]
  · rfl

def restorePointCounter:Program:=[
  .indexLiteral 190335 0 1,.indexAdd 181220 190332 190335 2,.indexAdd 180012 190333 190335 3,.indexLiteral 183048 1 4,.halt]

def pointCounterRestored (a:MachineState):MachineState:=
  {a with pc:=4,indices:=Function.update (Function.update (Function.update (Function.update a.indices 190335 0)
    181220 (a.indices 190332)) 180012 (a.indices 190333)) 183048 1}

theorem restore_point_counter (a:MachineState) (pc:a.pc=0):
    execute restorePointCounter 4 a=some (pointCounterRestored a) ∧ Halted restorePointCounter (pointCounterRestored a):=by
  constructor
  · simp [execute,step,restorePointCounter,pointCounterRestored,pc,Function.update_apply]
  · rfl

def sourcePathBody:=sequenceProgram (sequenceProgram readPointArgs pointPathProgram) restorePointCounter

/-- Reads the jth physical complex source then emits its two complete
axis paths. The outer loop count and position are both restored. -/
theorem source_path_body (a:MachineState) (pc:a.pc=0) (z:ℂ) (T:ℕ) (rad:‖z‖≤2)
    (depth:a.indices 190302=T)
    (re:a.memory (a.indices 190330+2*a.indices 181220)=z.re)
    (im:a.memory (a.indices 190330+2*a.indices 181220+1)=z.im):
    ∃ t f,execute sourcePathBody t a=some f ∧ Halted sourcePathBody f ∧ t≤28*(T+1)+43 ∧
      f.indices 31=a.indices 31+2*(T+1) ∧
      (∀ j,j≤T → f.memory (a.indices 31+j)=(((sourceKey (cellWidth j) z).1:ℤ):ℝ) ∧
         f.memory (a.indices 31+(T+1)+j)=(((sourceKey (cellWidth j) z).2:ℤ):ℝ)) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+2*(T+1)≤y → f.memory y=a.memory y) ∧
      f.indices 181220=a.indices 181220 ∧ f.indices 180012=a.indices 180012 ∧ f.indices 183048=1 ∧
      f.indices 190302=T ∧ f.indices 190330=a.indices 190330 ∧
      (∀ k,k∉axisUsed → (k<190332 ∨ 190335<k) → f.indices k=a.indices k) ∧
      ∀ k,k<190300 ∨ 190321<k → f.registers k=a.registers k:=by
  obtain ⟨read,hr⟩:=read_point_args a pc
  let b:={pointRead a with pc:=0}
  have bre:b.registers 190300=z.re:=by simpa [b,pointRead,Function.update_apply] using re
  have bim:b.registers 190320=z.im:=by simpa [b,pointRead,Function.update_apply] using im
  have bd:b.indices 190302=T:=by simpa [b,pointRead,Function.update_apply] using depth
  obtain ⟨u,h,ex,hx,price,front,words,other,ix,rx⟩:=generate_point_paths b rfl z T rad bre bim bd
  let c:={relocateState readPointArgs.length h with pc:=0}
  obtain ⟨restore,hs⟩:=restore_point_counter c rfl
  have priorRun:=execute_sequence _ _ _ _ _ _ _ read hr ex
  have idx(k:ℕ)(none:k∉axisUsed)(out:k<190332 ∨ 190335<k):c.indices k=a.indices k:=by
    change h.indices k=a.indices k;rw [ix k none]
    simp [b,pointRead,Function.update_apply,show k≠190332 by omega,show k≠190333 by omega,show k≠190334 by omega,show k≠190335 by omega]
  have cur:c.indices 190332=a.indices 181220:=by
    change h.indices 190332=_;rw [ix _ (by decide)];simp [b,pointRead,Function.update_apply]
  have total:c.indices 190333=a.indices 180012:=by
    change h.indices 190333=_;rw [ix _ (by decide)];simp [b,pointRead,Function.update_apply]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ priorRun (halted_sequence _ _ _ hx) restore,halted_sequence _ _ _ hs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · simpa [relocateState,pointCounterRestored,c,b,pointRead,Function.update_apply] using front
  · simpa [relocateState,pointCounterRestored,c,b,pointRead,Function.update_apply] using words
  · simpa [relocateState,pointCounterRestored,c,b,pointRead,Function.update_apply] using other
  · simpa [relocateState,pointCounterRestored,Function.update_apply] using cur
  · simpa [relocateState,pointCounterRestored,Function.update_apply] using total
  · rfl
  · change (pointCounterRestored c).indices 190302=_
    simpa [relocateState,pointCounterRestored,Function.update_apply] using (idx _ (by decide) (by decide)).trans depth
  · change (pointCounterRestored c).indices 190330=_
    simpa [relocateState,pointCounterRestored,Function.update_apply] using idx 190330 (by decide) (by decide)
  · intro k none out;change (pointCounterRestored c).indices k=_
    have a1:k≠181220:=by intro eq;subst k;exact none (by decide)
    have a2:k≠180012:=by intro eq;subst k;exact none (by decide)
    have a3:k≠183048:=by intro eq;subst k;exact none (by decide)
    simpa [relocateState,pointCounterRestored,Function.update_apply,a1,a2,a3,show k≠190335 by omega] using idx k none out
  · intro k out;change h.registers k=_;rw [rx k out]
    simp [b,pointRead,Function.update_apply,show k≠190300 by omega,show k≠190320 by omega]
end NLARootBatch.MomentGeometry
end
