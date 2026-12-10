module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTaylorRatiosWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStoreLowFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry
open NLANaturalIndexCode NLABalancedRecoveryStageSequence
def nearReadArgs (side:Bool):List Assignment:=[
  .literal 193188 1,.literal 193189 2,.mul 193190 190453 193189,.add 193190 113707 193190,
  .add 193191 193190 193188,.mul 193192 190566 193189,.add 193192 (lowSlotBase side+3) 193192,
  .add 193193 193192 193188,.add 193194 193184 193188]
def nearWordLoads(side:Bool):Program:=[
  .read 190410 193190 1,.read 190411 193191 2,.read 190412 193192 3,.read 190413 193193 4,
  .read 190401 193184 5,.read 190402 193194 6,.literal 193199 0 7,
  if side then .sub 190411 193199 190411 8 else .add 190411 193199 190411 8,.halt]
def loadedNear (side:Bool)(a:MachineState):MachineState:=
  let rx:=a.memory (a.indices 193190)
  let ix:=a.memory (a.indices 193191)
  let v:=Function.update (Function.update a.registers 190410 rx) 190411 ix
  let v:=Function.update (Function.update v 190412 (a.memory (a.indices 193192))) 190413 (a.memory (a.indices 193193))
  let v:=Function.update (Function.update v 190401 (a.memory (a.indices 193184))) 190402 (a.memory (a.indices 193194))
  let v:=Function.update v 193199 0
  {a with pc:=8, registers:=Function.update v 190411 (if side then -ix else ix)}
def prepareNearSources(side:Bool):=sequenceProgram (program (nearReadArgs side)) (nearWordLoads side)
theorem near_sources(side:Bool)(a:MachineState)(pc:a.pc=0):
    ∃ f,execute (prepareNearSources side) 18 a=some f ∧ Halted (prepareNearSources side) f ∧
      pointAt f=(if side then star (NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453))
                  else NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453)) ∧
      cellCenterAt f=NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+3)) (a.indices 190566) ∧
      termAt f=NLAPolynomialDegree.readComplex a.memory (a.indices 193184) 0 ∧ f.memory=a.memory ∧
      (∀ k,k<193188 ∨ 193194<k → f.indices k=a.indices k) ∧
      ∀ k,k∉[190410,190411,190412,190413,190401,190402,193199] → f.registers k=a.registers k:=by
  have init:=program_correct (nearReadArgs side) a pc
  let c:MachineState:={run (nearReadArgs side) a with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have cfg:c.indices 193190=a.indices 113707+2*a.indices 190453 ∧ c.indices 193191=a.indices 113707+2*a.indices 190453+1 ∧
      c.indices 193192=a.indices (lowSlotBase side+3)+2*a.indices 190566 ∧ c.indices 193193=a.indices (lowSlotBase side+3)+2*a.indices 190566+1 ∧
      c.indices 193184=a.indices 193184 ∧ c.indices 193194=a.indices 193184+1:=by
    cases side <;> simp [c,nearReadArgs,lowSlotBase,run,applyAssignment,destination,value,Nat.mul_comm]
  generalize ce:c=d at cfg cm
  have dp:d.pc=0:=by rw [←ce]
  obtain ⟨x,xi,y,yi,n,ni⟩:=cfg
  have run:execute (nearWordLoads side) 8 d=some (loadedNear side d):=by
    cases side <;> simp [execute,step,nearWordLoads,loadedNear,dp]
  have halt:Halted (nearWordLoads side) (loadedNear side d):=by cases side <;>rfl
  have move:execute (nearWordLoads side) 8 c=some (loadedNear side d):=ce ▸ run
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 move,halted_sequence _ _ _ halt,?_,?_,?_,cm,?_,?_⟩
  · change pointAt (loadedNear side d)=_
    cases side <;> apply Complex.ext <;> simp [pointAt,loadedNear,NLAPolynomialDegree.readComplex,x,xi,cm]
  · change cellCenterAt (loadedNear side d)=_
    apply Complex.ext <;> simp [cellCenterAt,loadedNear,NLAPolynomialDegree.readComplex,y,yi,cm]
  · change termAt (loadedNear side d)=_
    apply Complex.ext <;> simp [termAt,loadedNear,NLAPolynomialDegree.readComplex,n,ni,cm]
  · intro k away;change d.indices k=a.indices k;rw [←ce];apply run_index_outside (nearReadArgs side) a k
    intro op m eq
    have miss:k∉(nearReadArgs side).map destination:=by simp [nearReadArgs,destination];omega
    exact miss (List.mem_map.mpr ⟨op,m,eq.symm⟩)
  · intro k away;simp at away
    change (loadedNear side d).registers k=a.registers k
    simp only [loadedNear,Function.update_apply];simp [away];rw [←ce];exact congrFun (run_reals (nearReadArgs side) a) k
end NLARootBatch.LocalTarget
end
