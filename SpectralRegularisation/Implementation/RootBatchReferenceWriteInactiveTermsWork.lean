module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricSeriesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLABalancedRecoveryStageSequence

def clearFeatureTerm:Program:=[.literal 190401 0 1,.literal 190402 0 2,.halt]
def clearTermState (a:MachineState):MachineState:={a with pc:=2,registers:=Function.update (Function.update a.registers 190401 0) 190402 0}
def writeInactiveTerms:=sequenceProgram clearFeatureTerm (countedGroups emitGeometricTerm)

theorem write_inactive_terms (s:ℕ) (a:MachineState) (pc:a.pc=0) (n:a.indices 180012=s):
    ∃ t f,execute writeInactiveTerms t a=some f ∧ Halted writeInactiveTerms f ∧ t≤14*s+7 ∧
      (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=0) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      (∀ q,q∉termIndexChanges → f.indices q=a.indices q) ∧ ∀ q,q∉termRealChanges → f.registers q=a.registers q:=by
  let b:=clearTermState a
  have zero:execute clearFeatureTerm 2 a=some b:=by simp [b,clearFeatureTerm,clearTermState,execute,step,pc]
  have stop:Halted clearFeatureTerm b:=rfl
  let e:={b with pc:=0}
  have val:termAt e=0:=by apply Complex.ext <;> simp [termAt,e,b,clearTermState]
  obtain ⟨t,f,go,hf,cp,data,_,frame,fi,fr⟩:=emit_geometric_series s e rfl n
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ zero stop go,halted_sequence _ _ _ hf,by omega,?_,frame,fi,?_⟩
  · intro q safe;change NLAPolynomialDegree.readComplex f.memory (e.indices 190405) q=0;simpa only [val,zero_mul] using data q safe
  · intro q safe;refine (fr q safe).trans ?_;simp [termRealChanges] at safe;simp [e,b,clearTermState,Function.update_apply,safe]
end NLARootBatch.MomentGeometry
end
