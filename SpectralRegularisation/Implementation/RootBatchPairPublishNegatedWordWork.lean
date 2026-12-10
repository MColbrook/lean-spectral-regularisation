module

public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation
def publishNegated:Program:=[.indexLiteral 3 1 1,.indexAdd 4 187221 3 2,
 .read 0 187221 3,.read 1 4 4,.sub 2 0 0 5,
 .sub 3 2 0 6,.sub 4 2 1 7,.indexAdd 5 187222 3 8,.write 187222 3 9,.write 5 4 10,
 .indexAdd 187207 187207 3 11,.halt]
def scalarWord (a:MachineState):ℂ:=NLAPolynomialDegree.readComplex a.memory (a.indices 187221) 0
def loadedScalar (a:MachineState):MachineState:={a with pc:=4, indices:=Function.update (Function.update a.indices 3 1) 4 (a.indices 187221+1), registers:=Function.update (Function.update a.registers 0 (scalarWord a).re) 1 (scalarWord a).im}
def writtenScalar (a:MachineState):MachineState:={loadedScalar a with pc:=11, indices:=Function.update (Function.update (loadedScalar a).indices 5 (a.indices 187222+1)) 187207 (a.indices 187207+1), registers:=Function.update (Function.update (Function.update (loadedScalar a).registers 2 0) 3 (-(scalarWord a).re)) 4 (-(scalarWord a).im), memory:=Function.update (Function.update a.memory (a.indices 187222) (-(scalarWord a).re)) (a.indices 187222+1) (-(scalarWord a).im)}
theorem publish_negated (a:MachineState) (pc:a.pc=0):
    ∃ f,execute publishNegated 11 a=some f ∧ Halted publishNegated f ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 187222) 0= -scalarWord a ∧
      f.indices 187207=a.indices 187207+1 ∧
      (∀ x,x<a.indices 187222 ∨ a.indices 187222+2≤x → f.memory x=a.memory x) ∧
      (∀ k,5<k → k≠187207 → f.indices k=a.indices k) ∧ ∀ k,4<k → f.registers k=a.registers k:=by
  have load:execute publishNegated 4 a=some (loadedScalar a):=by
    simp [execute,step,publishNegated,pc,loadedScalar,scalarWord,NLAPolynomialDegree.readComplex]
  have write:execute publishNegated 7 (loadedScalar a)=some (writtenScalar a):=by
    simp [execute,step,publishNegated,writtenScalar,loadedScalar,scalarWord,NLAPolynomialDegree.readComplex]
  refine ⟨writtenScalar a,by rw [show 11=4+7 by decide,execute_add,load,Option.bind_some];exact write,rfl,?_,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [writtenScalar,NLAPolynomialDegree.readComplex]
  · simp [writtenScalar]
  · intro x hx;simp [writtenScalar,Function.update_of_ne (show x≠a.indices 187222+1 by omega),Function.update_of_ne (show x≠a.indices 187222 by omega)]
  · intro k hk ne;simp [writtenScalar,loadedScalar,Function.update_of_ne ne,Function.update_of_ne (show k≠3 by omega),
      Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega)]
  · intro k hk;simp [writtenScalar,loadedScalar,Function.update_of_ne (show k≠0 by omega),Function.update_of_ne (show k≠1 by omega),
      Function.update_of_ne (show k≠2 by omega),Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega)]
end NLARootBatch.Pairing
end
