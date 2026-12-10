module


public import SpectralRegularisation.Implementation.RootAssemblyChildCropWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateCallReturnWork
public import SpectralRegularisation.Implementation.RootSeedOrdinaryMatrixProductWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence
 NLAMatrixMemoryRefinement NLARootSeedOrdinaryMatrixProduct NLAOrdinaryRectangularProductProgram NLARootAssemblyPrivateReturn

def leftArgs : List Assignment := [
  .literal 150120 0,.literal 150123 6,.literal 150124 2,
  .mul 150121 114013 114013,.mul 150121 150123 150121,.mul 150125 150124 114013,.add 150121 150121 150125,
  .add 150121 150100 150121,.mul 150122 150082 150082,.mul 150122 150124 150122,.add 150122 150121 150122,
  .add 47000 150082 150120,.add 47001 150082 150120,.add 47002 91063 150120,
  .add 47003 91065 150120,.add 47004 150121 150120]

def rightArgs : List Assignment := [
  .add 47000 150082 150120,.add 47001 150082 150120,.add 47002 150121 150120,
  .add 47003 91064 150120,.add 47004 150122 150120]

def leftProduct := sequenceProgram (program leftArgs) matrixProgram
def rightProduct := sequenceProgram (program rightArgs) matrixProgram
def conjugate := sequenceProgram leftProduct rightProduct

theorem left_words (s:MachineState) :
    let n:=s.indices 150082
    let d:=s.indices 114013
    let out:=s.indices 150100+words d
    let g:=run leftArgs {s with pc:=0}
    g.indices 47000=n ∧ g.indices 47001=n ∧ g.indices 47002=s.indices 91063 ∧
    g.indices 47003=s.indices 91065 ∧ g.indices 47004=out ∧ g.indices 150121=out ∧
    g.indices 150122=out+2*(n*n) ∧ g.indices 150120=0 ∧ g.indices 150082=n ∧ g.indices 91064=s.indices 91064 := by
  simp [leftArgs,run,applyAssignment,destination,value,words,Nat.mul_assoc]

theorem right_words (s:MachineState) (zero:s.indices 150120=0) :
    let g:=run rightArgs {s with pc:=0}
    g.indices 47000=s.indices 150082 ∧ g.indices 47001=s.indices 150082 ∧
    g.indices 47002=s.indices 150121 ∧ g.indices 47003=s.indices 91064 ∧ g.indices 47004=s.indices 150122 := by
  simp [rightArgs,run,applyAssignment,destination,value,zero]

end NLARootAssemblyShiftWrite
end
