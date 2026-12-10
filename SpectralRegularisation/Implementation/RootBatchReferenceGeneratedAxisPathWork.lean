module

public import SpectralRegularisation.Implementation.RootBatchReferenceAxisPathBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

/-- Dimension/budget control at 190302 is external. The setup reserves
one word per level at the old frontier and initializes both axis fields.
The source coordinate already resides in real register 190300. -/
def startAxisPath:Program:=[.indexLiteral 190300 0 1,.indexAdd 190305 31 190300 2,
  .indexLiteral 190310 1 3,.indexAdd 180012 190302 190310 4,.indexAdd 31 31 180012 5,
  .literal 190301 0 6,.literal 190302 8 7,.halt]

def axisStarted (a:MachineState):MachineState:=
  let n:=a.indices 190302+1
  let i1:=Function.update (Function.update a.indices 190300 0) 190305 (a.indices 31)
  let i2:=Function.update (Function.update i1 190310 1) 180012 n
  { a with
    pc:=7
    indices:=Function.update i2 31 (a.indices 31+n)
    registers:=Function.update (Function.update a.registers 190301 0) 190302 8 }

theorem start_axis_path (a:MachineState) (pc:a.pc=0):
    execute startAxisPath 7 a=some (axisStarted a) ∧ Halted startAxisPath (axisStarted a):=by
  constructor
  · simp [execute,step,startAxisPath,axisStarted,pc,Function.update_apply]
  · rfl

def buildAxisPath:=sequenceProgram startAxisPath (countedGroups axisPathBody)

theorem generate_axis_path (a:MachineState) (pc:a.pc=0) (x:ℝ) (T:ℕ) (rad:|x|≤2)
    (point:a.registers 190300=x) (levels:a.indices 190302=T):
    ∃ t f,execute buildAxisPath t a=some f ∧ Halted buildAxisPath f ∧ t≤14*(T+1)+12 ∧
      (∀ j,j≤T → f.memory (a.indices 31+j)=((axisKey (cellWidth j) x:ℤ):ℝ)) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+T+1≤y → f.memory y=a.memory y):=by
  classical
  obtain ⟨prep,hprep⟩:=start_axis_path a pc
  let b:={axisStarted a with pc:=0}
  let c:=groupStart b
  have rootaxis:axisKey (cellWidth 0) x=0:=by
    have hr:‖(x:ℂ)‖≤2:=by simpa using rad
    have eq:=congrArg Prod.fst (root_key hr);exact eq
  have count:b.indices 180012=T+1:=by simp [b,axisStarted,Function.update_apply,levels]
  have start:AxisPathState x (a.indices 31) a.memory 0 c:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [c,groupStart,b,axisStarted,run_reals,Function.update_apply] using point
    · simp [c,groupStart,b,axisStarted,run_reals,Function.update_apply,cellWidth]
    · have rk:axisKey 8 x=0:=by simpa [cellWidth] using rootaxis
      norm_num [c,groupStart,b,axisStarted,run_reals,axisCenter,cellWidth,rk]
    · simp [c,groupStart,groupSetup,run,applyAssignment,destination,value,b,axisStarted,Function.update_apply,rootaxis]
    · simp [c,groupStart,groupSetup,run,applyAssignment,destination,value,b,axisStarted,Function.update_apply]
    · intro j bad;omega
    · intro y _;change (run groupSetup b).memory y=_;rw [run_memory];rfl
  obtain ⟨times,last,len,_,_,lastData,exec,hh,charge⟩:=execute_counted_groups axisPathBody (T+1) _
    (fun _=>12) (axis_path_step x (a.indices 31) (T+1) a.memory) b rfl count start
  obtain ⟨_,_,_,_,_,past,other⟩:=lastData
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hprep exec,halted_sequence _ _ _ hh,?_,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at charge
    omega
  · intro j hj;exact past j (by omega)
  · intro y hy;exact other y (by omega)
end NLARootBatch.MomentGeometry
end
