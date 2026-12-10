module

public import SpectralRegularisation.Implementation.RootBatchReferenceAxisPathFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

theorem generate_axis_path_framed (a:MachineState) (pc:a.pc=0) (x:ℝ) (T:ℕ) (rad:|x|≤2)
    (point:a.registers 190300=x) (levels:a.indices 190302=T):
    ∃ t f,execute buildAxisPath t a=some f ∧ Halted buildAxisPath f ∧ t≤14*(T+1)+12 ∧
      (∀ j,j≤T → f.memory (a.indices 31+j)=((axisKey (cellWidth j) x:ℤ):ℝ)) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+T+1≤y → f.memory y=a.memory y) ∧
      f.indices 31=a.indices 31+(T+1) ∧ (∀ k,k∉axisUsed → f.indices k=a.indices k) ∧
      ∀ k,k<190301 ∨ 190305<k → f.registers k=a.registers k:=by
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
  have initial:FramedAxisPath x (a.indices 31) a (T+1) 0 c:=by
    refine ⟨start,?_,?_,?_⟩
    · simp [c,groupStart,groupSetup,run,applyAssignment,destination,value,b,axisStarted,levels]
    · intro k outside
      have ne(v:ℕ)(hv:v∈axisUsed):k≠v:=fun e=>outside (e ▸ hv)
      simp [c,groupStart,groupSetup,run,applyAssignment,destination,value,b,axisStarted,Function.update_apply,
        ne 31 (by decide),ne 180012 (by decide),ne 181220 (by decide),ne 183048 (by decide),ne 190300 (by decide),ne 190305 (by decide),ne 190310 (by decide)]
    · intro k out
      simp [c,groupStart,b,axisStarted,run_reals,Function.update_apply,show k≠190301 by omega,show k≠190302 by omega]
  obtain ⟨times,last,len,_,_,lastData,exec,hh,charge⟩:=execute_counted_groups axisPathBody (T+1) _
    (fun _=>12) (axis_path_frame_step x (a.indices 31) (T+1) a) b rfl count initial

  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hprep exec,halted_sequence _ _ _ hh,?_,?_,?_,lastData.front,lastData.indexFrame,lastData.realFrame⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at charge
    omega
  · intro j hj;exact lastData.past j (by omega)
  · intro y hy;exact lastData.other y (by omega)
end NLARootBatch.MomentGeometry
end
