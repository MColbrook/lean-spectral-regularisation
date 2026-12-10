module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSearchNearWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def resetFinestTarget:Program:=[.indexLiteral 193234 0 1,.indexAdd 190345 190302 193234 2,
  .literal 193235 (1/2) 3,.mul 190368 190368 193235 4,.halt]
def finestTargetState(a:MachineState):MachineState:={ a with
    pc := 4
    indices := Function.update (Function.update a.indices 193234 0) 190345 (a.indices 190302)
    registers := Function.update (Function.update a.registers 193235 (1/2)) 190368 (a.registers 190368*(1/2))}
theorem reset_finest_target {T:ℕ}(a:MachineState)(pc:a.pc=0)(depth:a.indices 190302=T)(radix:a.registers 190368=(2:ℝ)^(T+1)):
    let f:=finestTargetState a
    execute resetFinestTarget 4 a=some f ∧ Halted resetFinestTarget f ∧ f.indices 190345=T ∧
      f.registers 190368=(2:ℝ)^T ∧ f.memory=a.memory ∧
      (∀ j,j≠190345 → j≠193234 → f.indices j=a.indices j) ∧ ∀ j,j≠190368 → j≠193235 → f.registers j=a.registers j:=by
  intro f
  refine ⟨?_,rfl,?_,?_,rfl,?_,?_⟩
  · simp [f,finestTargetState,resetFinestTarget,execute,step,pc]
  · simp [f,finestTargetState,depth]
  · simp [f,finestTargetState,radix,pow_succ] <;>ring
  · intro j o p;simp [f,finestTargetState,Function.update_apply,o,p]
  · intro j o p;simp [f,finestTargetState,Function.update_apply,o,p]
def reloadFinestTarget:=sequenceProgram resetFinestTarget loadTargetLevel
theorem reload_finest_target {k T start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:TargetScanGeometry x z T start frozen a)(radix:a.registers 190368=(2:ℝ)^(T+1)):
    ∃ f,execute reloadFinestTarget 12 a=some f ∧ Halted reloadFinestTarget f ∧
      WindowReady x T start (sourceKey (cellWidth T) z) f ∧ TargetScanGeometry x z T start frozen f ∧ f.memory=a.memory ∧
      (∀ j,j≠190345 → j≠193234 → j<193216 ∨ 193218<j → f.indices j=a.indices j) ∧
      ∀ j,j≠190368 → j≠193235 → j≠190495 → j≠190496 → f.registers j=a.registers j:=by
  obtain ⟨reset,hr,lev,rx,bm,bi,br⟩:=reset_finest_target a pc ctx.maxDepth radix
  let c:MachineState:={finestTargetState a with pc:=0}
  have cg:TargetScanGeometry x z T start frozen c:=by
    apply ctx.transport (f:=c) (by change frozen≤(finestTargetState a).indices 31;rw [bi _ (by decide) (by decide)];exact ctx.present)
      (fun j _=>congrFun bm j)
    · intro j hit;exact bi j (by simp [geometryPorts] at hit;omega) (by simp [geometryPorts] at hit;omega)
    · exact Complex.ext (br 190410 (by decide) (by decide)) (br 190411 (by decide) (by decide))
  have scene:=cg.levelScene T le_rfl lev rx
  obtain ⟨f,op,hf,win,mem,ix,re⟩:=load_target_level x z T T start c rfl scene.dimension scene.level scene.maxDepth
    scene.stride scene.startAddr scene.depth scene.leaves scene.radix scene.room scene.stored scene.keyX scene.keyY
  have cfg:TargetScanGeometry x z T start frozen (relocateState resetFinestTarget.length f):=by
    apply cg.transport (f:=relocateState resetFinestTarget.length f) (by change frozen≤f.indices 31;rw [ix _ (by decide)];exact cg.present) (fun j _=>congrFun mem j)
    · intro j hit;exact ix j (by simp [geometryPorts] at hit;omega)
    · exact Complex.ext (re _ (by decide) (by decide)) (re _ (by decide) (by decide))
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ reset hr op,halted_sequence _ _ _ hf,win.relocated _,cfg,mem.trans bm,
    fun j a1 a2 a3=>(ix j a3).trans (bi j a1 a2), fun j a1 a2 a3 a4=>(re j a3 a4).trans (br j a1 a2)⟩
end NLARootBatch.LocalTarget
end
