module

public import SpectralRegularisation.Implementation.RootBatchReferenceSourceStreamFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode

def featureChunkArgs:List Assignment:=[
  .literal 191111 0,.literal 191112 2,
  .add 191108 180012 191111,.add 191109 181220 191111,.add 191110 183048 191111,
  .add 190452 185241 191111,.add 190451 191103 191111,.add 180012 191105 191111,
  .mul 190405 181220 191105,.mul 190405 190405 191112,.add 190405 191100 190405]
def featureChunkScratch:List ℕ:=[191111,191112,191108,191109,191110,190452,190451,180012,190405]
theorem feature_chunk_args (a:MachineState):
    let f:=run featureChunkArgs a
    f.indices 191108=a.indices 180012 ∧ f.indices 191109=a.indices 181220 ∧ f.indices 191110=a.indices 183048 ∧
    f.indices 190452=a.indices 185241 ∧ f.indices 190451=a.indices 191103 ∧ f.indices 180012=a.indices 191105 ∧
    f.indices 190405=a.indices 191100+2*(a.indices 181220*a.indices 191105) ∧
    ∀ t,t∉featureChunkScratch → f.indices t=a.indices t:=by
  intro f
  have out j (ok:j∉featureChunkScratch):f.indices j=a.indices j:=by
    simp [featureChunkScratch] at ok
    simp [f,featureChunkArgs,run,applyAssignment,destination,value,Function.update_apply,ok]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,out⟩ <;>
    simp [f,featureChunkArgs,run,applyAssignment,destination,value,Nat.mul_comm]

def advanceFeaturePosition:Program:=[
  .indexLiteral 191111 0 1,.indexLiteral 191112 1 2,
  .indexAdd 180012 191108 191111 3,.indexAdd 181220 191109 191111 4,.indexAdd 183048 191110 191111 5,
  .indexAdd 191103 191103 191112 6,.indexBranchLT 191103 191106 9 7,
  .indexLiteral 191103 0 8,.indexAdd 191102 191102 191112 9,.halt]

def featurePositionResult (a:MachineState) (row col:ℕ):MachineState:=
  {a with pc:=9,indices:=Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update a.indices 191111 0) 191112 1) 180012 (a.indices 191108)) 181220 (a.indices 191109))
    183048 (a.indices 191110)) 191103 col) 191102 row}

theorem advance_feature_position (a:MachineState) (pc:a.pc=0) (cap:a.indices 191103<a.indices 191106):
    let k:=a.indices 191106
    let b:=a.indices 191103
    let j:=a.indices 191102
    ∃ t f,execute advanceFeaturePosition t a=some f ∧ Halted advanceFeaturePosition f ∧ t≤9 ∧
      f.indices 191102*k+f.indices 191103=j*k+b+1 ∧ f.indices 191103<k ∧
      f.indices 180012=a.indices 191108 ∧ f.indices 181220=a.indices 191109 ∧ f.indices 183048=a.indices 191110 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ l,l∉[191111,191112,180012,181220,183048,191103,191102] → f.indices l=a.indices l:=by
  intro k b j
  have choice:∃ t row col,execute advanceFeaturePosition t a=some (featurePositionResult a row col) ∧
      t≤9 ∧ row*k+col=j*k+b+1 ∧ col<k:=by
    by_cases earlier:b+1<k
    · refine ⟨7,j,b+1,?_,by decide,by omega,earlier⟩
      change a.indices 191103+1<a.indices 191106 at earlier
      simp [advanceFeaturePosition,execute,step,pc,featurePositionResult,b,j,earlier,
        Function.update_idem,Function.update_self]
    · have eq:b+1=k:=by change b<k at cap;omega
      refine ⟨9,j+1,0,?_,by decide,?_,by change b<k at cap;omega⟩
      · change ¬a.indices 191103+1<a.indices 191106 at earlier
        simp [advanceFeaturePosition,execute,step,pc,featurePositionResult,b,j,earlier,Function.update_idem]
      · rw [Nat.add_mul,Nat.one_mul,Nat.add_zero,←eq];omega
  obtain ⟨t,row,col,go,cost,linear,fit⟩:=choice
  refine ⟨_,_,go,rfl,cost,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simpa [featurePositionResult] using linear
  · simpa [featurePositionResult] using fit
  · simp [featurePositionResult]
  · simp [featurePositionResult]
  · simp [featurePositionResult]
  · intro l ok;simp at ok;simp [featurePositionResult,Function.update_apply,ok]
end NLARootBatch.MomentGeometry
end
