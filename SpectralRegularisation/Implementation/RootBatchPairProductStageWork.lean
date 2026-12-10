module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAGeneralRectangularProductWords NLAPolynomialDegree
/-- All high ports point to the data for a single target. -/
def productArgs (finish:Bool):List Assignment:=
  [.literal 3 0,.literal 47014 1,.add 47000 (if finish then 187201 else 187202) 3,
   (if finish then .literal 47001 1 else .add 47001 187201 3),
   .add 47002 (if finish then 187220 else 187213) 3,
   .add 47003 (if finish then 187215 else 187214) 3,.add 47004 (if finish then 187221 else 187220) 3]
def productStage (finish:Bool):=sequenceProgram (program (productArgs finish)) NLAGeneralRectangularProductProgram.matrixProgram
def innerSize (finish:Bool) (a:MachineState):ℕ:=a.indices (if finish then 187201 else 187202)
def outputSize (finish:Bool) (a:MachineState):ℕ:=if finish then 1 else a.indices 187201
def productLeft (finish:Bool) (a:MachineState):ℕ:=a.indices (if finish then 187220 else 187213)
def productRight (finish:Bool) (a:MachineState):ℕ:=a.indices (if finish then 187215 else 187214)
def productDest (finish:Bool) (a:MachineState):ℕ:=a.indices (if finish then 187221 else 187220)
theorem product_stage (done:Bool) (a:MachineState) (pc:a.pc=0)
    (safeL:productLeft done a+2*innerSize done a≤productDest done a)
    (safeR:productRight done a+2*innerSize done a*outputSize done a≤productDest done a):
    ∃ f,execute (productStage done) (8+NLAGeneralRectangularProductProgram.clock 1 (outputSize done a) (innerSize done a)) a=some f ∧
      Halted (productStage done) f ∧
      (∀ j,j<outputSize done a → NLAPolynomialDegree.readComplex f.memory (productDest done a) j=
        entryValue a.memory (outputSize done a) (innerSize done a) (productLeft done a) (productRight done a) 0 j) ∧
      (∀ x,x<productDest done a ∨ productDest done a+2*outputSize done a≤x → f.memory x=a.memory x) ∧
      (∀ k,47200≤k → f.indices k=a.indices k) ∧ ∀ k,8≤k → f.registers k=a.registers k:=by
  let c:={run (productArgs done) a with pc:=0}
  obtain ⟨first,hf,_⟩:=program_correct (productArgs done) a pc
  have mem:c.memory=a.memory:=run_memory _ _
  have regs:c.registers=a.registers:=run_reals _ _
  have hi (k:ℕ) (hk:47200≤k):c.indices k=a.indices k:=by
    cases done <;> simp [c,productArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,Function.update_of_ne (show k≠47004 by omega),Function.update_of_ne (show k≠47003 by omega),
        Function.update_of_ne (show k≠47002 by omega),Function.update_of_ne (show k≠47001 by omega),
        Function.update_of_ne (show k≠47000 by omega),Function.update_of_ne (show k≠47014 by omega),Function.update_of_ne (show k≠3 by omega)]
  have args:c.indices 47014=1 ∧ c.indices 47000=innerSize done a ∧ c.indices 47001=outputSize done a ∧
      c.indices 47002=productLeft done a ∧ c.indices 47003=productRight done a ∧ c.indices 47004=productDest done a:=by
    cases done <;> simp [c,productArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,
      innerSize,outputSize,productLeft,productRight,productDest]
  obtain ⟨hm,hk,hn,hl,hr,hb⟩:=args
  obtain ⟨f,go,stop,_,_,_,_,_,_,words,frame,ix,rr⟩:=NLAGeneralRectangularProductRoot.matrixProgram_correct 1
    (outputSize done a) (innerSize done a) (productLeft done a) (productRight done a) (productDest done a)
    c rfl hm hk hn hl hr hb (by simpa using safeL) safeR
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first hf go,halted_sequence _ _ _ stop,?_,?_,
    fun k hk=>(ix k hk).trans (hi k hk),fun k hk=>(rr k hk).trans (congrFun regs k)⟩
  · intro j hj
    change NLAPolynomialDegree.readComplex f.memory (productDest done a) j=_
    simpa only [Nat.zero_mul,Nat.zero_add,mem] using words 0 (by omega) j hj
  · intro x hx;exact (frame x (by simpa using hx)).trans (congrFun mem x)
end NLARootBatch.Pairing
end
