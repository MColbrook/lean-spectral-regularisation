module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalAxisChildWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver

def storeAxisKey:Program:=[.indexAdd 190306 190305 181220 1,.indexToReal 190305 190300 2,.write 190306 190305 3,.halt]
def axisKeyStored (s:MachineState):MachineState:=
  let ptr:=s.indices 190305+s.indices 181220
  { s with
    pc:=3
    indices:=Function.update s.indices 190306 ptr
    registers:=Function.update s.registers 190305 (s.indices 190300:ℝ)
    memory:=Function.update s.memory ptr (s.indices 190300:ℝ) }

theorem store_axis_key (s:MachineState) (pc:s.pc=0):
    execute storeAxisKey 3 s=some (axisKeyStored s) ∧ Halted storeAxisKey (axisKeyStored s):=by
  constructor
  · simp [execute,step,storeAxisKey,axisKeyStored,pc,Function.update_apply]
  · rfl

def axisPathBody:=sequenceProgram storeAxisKey axisStepProgram
structure AxisPathState (x:ℝ) (base:ℕ) (old:ℕ→ℝ) (j:ℕ) (s:MachineState):Prop where
  point:s.registers 190300=x
  width:s.registers 190302=cellWidth j
  center:s.registers 190301=axisCenter (cellWidth j) (axisKey (cellWidth j) x)
  key:(s.indices 190300:ℤ)=axisKey (cellWidth j) x
  baseWord:s.indices 190305=base
  past:∀ i,i<j → s.memory (base+i)=((axisKey (cellWidth i) x:ℤ):ℝ)
  other:∀ z,z<base ∨ base+j≤z → s.memory z=old z

theorem axis_path_step (x:ℝ) (B N:ℕ) (old:ℕ→ℝ):
    StepContract axisPathBody N (AxisPathState x B old) (fun _=>12):=by
  intro j more s atJ ready
  obtain ⟨store,hs⟩:=store_axis_key s atJ.pc
  let d:={axisKeyStored s with pc:=0}
  have ptr:d.indices 190305=B:=by simpa [d,axisKeyStored,Function.update_apply] using ready.baseWord
  have key:(d.indices 190300:ℤ)=axisKey (cellWidth j) x:=by simpa [d,axisKeyStored,Function.update_apply] using ready.key
  have rpoint:d.registers 190300=x:=by simpa [d,axisKeyStored,Function.update_apply] using ready.point
  have rwid:d.registers 190302=cellWidth j:=by simpa [d,axisKeyStored,Function.update_apply] using ready.width
  have rmid:d.registers 190301=axisCenter (cellWidth j) (axisKey (cellWidth j) x):=by simpa [d,axisKeyStored,Function.update_apply] using ready.center
  obtain ⟨f,ex,hf,code,mid,w,pnt,mem,ix,_⟩:=actual_axis_child d rfl x (cellWidth j) (cell_width_positive j) rpoint rwid rmid key
  let g:=relocateState storeAxisKey.length f
  have outCurr(s0:ℕ)(notKey:s0≠190300)(notDigit:s0≠190301)(notAddr:s0≠190306):g.indices s0=s.indices s0:=by
    change f.indices s0=s.indices s0;rw [ix s0 notKey notDigit];simp [d,axisKeyStored,Function.update_apply,notAddr]
  have stored:g.memory=Function.update s.memory (B+j) (s.indices 190300:ℝ):=by
    change f.memory=_;rw [mem];simp only [d,axisKeyStored,ready.baseWord,atJ.number]
  refine ⟨12,g,execute_sequence _ _ _ _ _ _ _ store hs ex,halted_sequence _ _ _ hf,
    (outCurr _ (by decide) (by decide) (by decide)).trans atJ.number,(outCurr _ (by decide) (by decide) (by decide)).trans atJ.count,
    (outCurr _ (by decide) (by decide) (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨pnt,?_,?_,?_,?_,?_,?_⟩
  · rw [cell_width_split];exact w
  · rw [cell_width_split];exact mid
  · rw [cell_width_split];change ((afterGroup g).indices 190300:ℤ)=_
    rw [after_group_index_frame _ _ (by decide)];exact code
  · exact (after_group_index_frame _ _ (by decide)).trans ((outCurr _ (by decide) (by decide) (by decide)).trans ready.baseWord)
  · intro i inside;change g.memory (B+i)=_;rw [stored]
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|lt
    · simp only [Function.update_self];exact_mod_cast ready.key
    · rw [Function.update_of_ne (show B+i≠B+j by omega)];exact ready.past i lt
  · intro z outside;change g.memory z=_;rw [stored,Function.update_of_ne (show z≠B+j by omega)]
    exact ready.other z (by omega)

end NLARootBatch.MomentGeometry
end
