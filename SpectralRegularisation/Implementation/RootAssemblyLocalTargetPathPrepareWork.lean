module

public import SpectralRegularisation.Implementation.RootBatchReferenceSourcePathBodyWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTaylorRatiosWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
def targetPathArgs : List Assignment := [.literal 193213 0,.literal 193214 2,.literal 193215 1,
  .add 193210 31 193213,.mul 193211 190453 193214,.add 193211 113707 193211,.add 193212 193211 193215]
def targetCoordinates(side:Bool):Program:=[.read 190300 193211 1,.read 190320 193212 2,.literal 193213 0 3,
  if side then .sub 190320 193213 190320 4 else .add 190320 193213 190320 4,
  .add 190410 190300 193213 5,.add 190411 190320 193213 6,.halt]
def targetCoordinateState(side:Bool)(a:MachineState):MachineState:=
  let x:=a.memory (a.indices 193211)
  let y:=a.memory (a.indices 193212)
  let yi:=if side then -y else y
  let r:=Function.update (Function.update (Function.update a.registers 190300 x) 190320 y) 193213 0
  let r:=Function.update (Function.update r 190320 yi) 190410 x
  {a with pc:=6,registers:=Function.update r 190411 yi}
def targetPathPrepare(side:Bool):=sequenceProgram (program targetPathArgs) (targetCoordinates side)
theorem prepare_target_path (side:Bool)(a:MachineState)(pc:a.pc=0)(z:ℂ)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453)=z):
    let point:=if side then star z else z
    ∃ f,execute (targetPathPrepare side) 14 a=some f ∧ Halted (targetPathPrepare side) f ∧
      f.registers 190300=point.re ∧ f.registers 190320=point.im ∧ pointAt f=point ∧
      f.indices 193210=a.indices 31 ∧ f.memory=a.memory ∧
      (∀ k,k<193210 ∨ 193215<k → f.indices k=a.indices k) ∧
      ∀ k,k∉[190300,190320,193213,190410,190411] → f.registers k=a.registers k:=by
  intro pt
  let c:MachineState:={run targetPathArgs a with pc:=0}
  have init:=program_correct targetPathArgs a pc
  have cfg:c.indices 193211=a.indices 113707+2*a.indices 190453 ∧ c.indices 193212=a.indices 113707+2*a.indices 190453+1 ∧ c.indices 193210=a.indices 31:=by
    simp [c,targetPathArgs,run,applyAssignment,destination,value,Nat.mul_comm]
  have cm:c.memory=a.memory:=run_memory _ _
  generalize eq:c=d at cfg cm
  have dp:d.pc=0:=by rw [←eq]
  obtain ⟨re,im,top⟩:=cfg
  have executeLoad:execute (targetCoordinates side) 6 d=some (targetCoordinateState side d):=by
    cases side <;> simp [targetCoordinates,targetCoordinateState,step,execute,dp]
  have halt:Halted (targetCoordinates side) (targetCoordinateState side d):=by cases side <;>rfl
  have real:a.memory (a.indices 113707+2*a.indices 190453)=z.re:=congrArg Complex.re node
  have imag:a.memory (a.indices 113707+2*a.indices 190453+1)=z.im:=congrArg Complex.im node
  have coord: (targetCoordinateState side d).registers 190300=pt.re ∧
      (targetCoordinateState side d).registers 190320=pt.im ∧ pointAt (targetCoordinateState side d)=pt:=by
    cases side <;> simp [pt,targetCoordinateState,pointAt,re,im,cm,real,imag] <;> apply Complex.ext <;> simp
  have loadC : execute (targetCoordinates side) 6 c=some (targetCoordinateState side d):=by rw [eq];exact executeLoad
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 loadC,halted_sequence _ _ _ halt,coord.1,coord.2.1,coord.2.2,top,cm,?_,?_⟩
  · intro k outside;change d.indices k=a.indices k;rw [←eq];apply run_index_outside targetPathArgs a k
    intro op hit bad
    have miss:k∉targetPathArgs.map destination:=by simp [targetPathArgs,destination];omega
    exact miss (List.mem_map.mpr ⟨op,hit,bad.symm⟩)
  · intro k outside;simp at outside
    change (targetCoordinateState side d).registers k=a.registers k
    simp [targetCoordinateState,Function.update_apply,outside];rw [←eq];exact congrFun (run_reals targetPathArgs a) k
end NLARootBatch.LocalTarget
end
