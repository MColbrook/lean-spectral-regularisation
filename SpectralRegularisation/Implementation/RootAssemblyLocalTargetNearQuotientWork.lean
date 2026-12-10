module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetNearSourceWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
open NLARootBatch.MomentConstruction
def writeNearTerm:Program:=[.indexLiteral 193187 1 1,.indexAdd 193186 193185 193187 2,.write 193185 190401 3,.write 193186 190402 4,.halt]
def nearTermState(a:MachineState):MachineState:=
  let out:=a.indices 193185
  {a with pc:=4,indices:=Function.update (Function.update a.indices 193187 1) 193186 (out+1), memory:=Function.update (Function.update a.memory out (a.registers 190401)) (out+1) (a.registers 190402)}
theorem write_near_term(a:MachineState)(pc:a.pc=0):
    ∃f,execute writeNearTerm 4 a=some f ∧ Halted writeNearTerm f ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=termAt a ∧
      (∀ z,z≠a.indices 193185 → z≠a.indices 193185+1 → f.memory z=a.memory z) ∧
      (∀ k,k≠193186 → k≠193187 → f.indices k=a.indices k) ∧ f.registers=a.registers:=by
  refine ⟨nearTermState a,?_,rfl,?_,?_,?_,rfl⟩
  · simp [writeNearTerm,nearTermState,step,execute,pc]
  · apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,nearTermState,termAt]
  · intro z h h';simp [nearTermState,Function.update_apply,h,h']
  · intro k h h';simp [nearTermState,Function.update_apply,h,h']
def resolveNearTerm(side:Bool):=sequenceProgram (prepareNearSources side) (sequenceProgram prepareTargetRatio writeNearTerm)
def targetNode(side:Bool)(a:MachineState):ℂ:=
  let z:=NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453)
  if side then star z else z
def localPole(side:Bool)(a:MachineState):ℂ:=
  NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+3)) (a.indices 190566)
theorem resolve_near_term (side:Bool)(a:MachineState)(pc:a.pc=0)(away:targetNode side a≠localPole side a):
    ∃ f,execute (resolveNearTerm side) 43 a=some f ∧ Halted (resolveNearTerm side) f ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=
        NLAPolynomialDegree.readComplex a.memory (a.indices 193184) 0/(targetNode side a-localPole side a) ∧
      (∀ z,z≠a.indices 193185 → z≠a.indices 193185+1 → f.memory z=a.memory z) ∧
      (∀ k,k<193186 ∨ 193194<k → f.indices k=a.indices k) ∧
      ∀ k,k∉[190401,190402,190403,190404,190410,190411,190412,190413,190415,190416,190417,190418,190419,190420,193199] →
        f.registers k=a.registers k:=by
  obtain ⟨b,read,hb,point,pole,term,bm,bi,br⟩:=near_sources side a pc
  let c:MachineState:={b with pc:=0}
  have pt:pointAt c=targetNode side a:=point
  have po:cellCenterAt c=localPole side a:=pole
  obtain ⟨d,rat,hd,_,out,di,dm,dr⟩:=prepare_target_ratio c rfl (by rwa [pt,po])
  let e:MachineState:={d with pc:=0}
  obtain ⟨f,wr,hf,val,mem,idx,reg⟩:=write_near_term e rfl
  have addr:e.indices 193185=a.indices 193185:=(congrFun di _).trans (bi _ (by decide))
  have result:=execute_sequence _ _ _ _ _ _ _ read hb (execute_sequence _ _ _ _ _ _ _ rat hd wr)
  refine ⟨_,result,halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,?_⟩
  · change NLAPolynomialDegree.readComplex f.memory _ 0=_
    rw [←addr,val];change termAt d=_;rw [out,pt,po,show termAt c=_ from term]
  · intro z h h';exact (mem z (addr.symm ▸ h) (by rwa [addr])).trans ((congrFun dm z).trans (congrFun bm z))
  · intro k ok;exact (idx k (by omega) (by omega)).trans ((congrFun di k).trans (bi k (by omega)))
  · intro k h;simp at h
    exact (congrFun reg k).trans ((dr k (by simp;tauto)).trans (br k (by simp;tauto)))
end NLARootBatch.LocalTarget
end
