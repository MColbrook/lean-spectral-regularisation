module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPathPrepareWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def singleTargetPath(side:Bool):=sequenceProgram (targetPathPrepare side) pointPathProgram
theorem actual_target_path (side:Bool)(a:MachineState)(pc:a.pc=0)(z:ℂ)(T:ℕ)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453)=z)
    (rad:‖z‖≤2)(depth:a.indices 190302=T):
    let point:=if side then star z else z
    ∃ t f,execute (singleTargetPath side) t a=some f ∧ Halted (singleTargetPath side) f ∧ t≤28*(T+1)+43 ∧
      f.indices 193210=a.indices 31 ∧ f.indices 31=a.indices 31+2*(T+1) ∧ pointAt f=point ∧
      (∀ h,h≤T → f.memory (a.indices 31+h)=((sourceKey (cellWidth h) point).1:ℝ) ∧
        f.memory (a.indices 31+(T+1)+h)=((sourceKey (cellWidth h) point).2:ℝ)) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+2*(T+1)≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉axisUsed → k<193210 ∨ 193215<k → f.indices k=a.indices k) ∧
      ∀ k,k<190300 ∨ 190321<k → k∉[190300,190320,193213,190410,190411] → f.registers k=a.registers k:=by
  intro pt
  obtain ⟨b,ex,hb,x,y,pointer,base,mem,ix,re⟩:=prepare_target_path side a pc z node
  let c:MachineState:={b with pc:=0}
  have rr:‖pt‖≤2:=by cases side <;>simpa [pt] using rad
  have front:c.indices 31=a.indices 31:=ix _ (by decide)
  obtain ⟨u,f,path,hf,fee,top,words,frame,fi,fr⟩:=generate_point_paths c rfl pt T rr x y ((ix _ (by decide)).trans depth)
  rw [front] at top words frame
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb path,halted_sequence _ _ _ hf,by omega,
    (fi _ (by decide)).trans base,top,?_,words,fun j cond=>(frame j cond).trans (congrFun mem j),
    fun j safe out=>(fi j safe).trans (ix j out),fun j safe out=>(fr j safe).trans (re j out)⟩
  apply Complex.ext
  · exact (fr 190410 (by decide)).trans (congrArg Complex.re pointer)
  · exact (fr 190411 (by decide)).trans (congrArg Complex.im pointer)
end NLARootBatch.LocalTarget
end
