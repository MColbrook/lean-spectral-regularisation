module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedTargetTermsWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLANaturalIndexCode

def routeTargetColumn:List Assignment:=[.literal 191413 0,.mul 191412 190451 190379,
  .add 190405 191411 191412,.add 190405 190405 191412,.add 180012 190379 191413]
def advanceTargetColumn:List Assignment:=[.literal 191413 1,.add 190451 190451 191413]
def targetColumnStep (side:Bool):Program:=sequenceProgram (program routeTargetColumn)
  (sequenceProgram (paddedTargetTerms side) (program advanceTargetColumn))
def targetColumnIKept (q:ℕ):Prop:=maskIxKept q ∧ q∉[191413,191412,190405,180012,190451]
instance(q:ℕ):Decidable (targetColumnIKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem target_column_route (a:MachineState):
    let g:=run routeTargetColumn a
    g.indices 190405=a.indices 191411+2*(a.indices 190451*a.indices 190379) ∧
      g.indices 180012=a.indices 190379 ∧
      ∀ q,q∉[191413,191412,190405,180012] → g.indices q=a.indices q:=by
  intro g
  refine ⟨?_,?_,?_⟩
  · simp [g,routeTargetColumn,run,applyAssignment,destination,value,two_mul,Nat.add_assoc]
  · simp [g,routeTargetColumn,run,applyAssignment,destination,value]
  · intro q ok;simp at ok;simp [g,routeTargetColumn,run,applyAssignment,destination,value,Function.update_apply,ok]
theorem target_column_advance (a:MachineState):
    let g:=run advanceTargetColumn a
    g.indices 190451=a.indices 190451+1 ∧ ∀ q,q≠191413 → q≠190451 → g.indices q=a.indices q:=by
  intro g;constructor
  · simp [g,advanceTargetColumn,run,applyAssignment,destination,value]
  · intro q nq nr;simp [g,advanceTargetColumn,run,applyAssignment,destination,value,Function.update_apply,nq,nr]
end NLARootBatch.MomentGeometry
end
