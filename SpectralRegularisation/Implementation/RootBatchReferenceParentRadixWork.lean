module

public import SpectralRegularisation.Implementation.RootBatchReferenceRepresentativePathWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLocalCellAcceptanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def setParentRadix:Program:=[.literal 190530 0 1,.add 190531 190368 190530 2,.indexLiteral 190532 0 3,
  .indexBranchLT 190532 190345 4 6,.literal 190533 (1/2) 5,.mul 190368 190368 190533 6,.halt]
def parentRadixState (a:MachineState) (half:Bool):MachineState:=
  let r:=Function.update (Function.update a.registers 190530 0) 190531 (a.registers 190368)
  let r':=if half then Function.update (Function.update r 190533 (1/2)) 190368 (a.registers 190368*(1/2)) else r
  {a with pc:=6,registers:=r',indices:=Function.update a.indices 190532 0}
theorem set_parent_radix (h:ℕ) (a:MachineState) (pc:a.pc=0) (level:a.indices 190345=h)
    (radix:a.registers 190368=(2:ℝ)^h):
    ∃ t f,execute setParentRadix t a=some f ∧ Halted setParentRadix f ∧ t≤6 ∧
      f.registers 190368=(2:ℝ)^(h-1) ∧ f.registers 190531=(2:ℝ)^h ∧ f.memory=a.memory ∧
      (∀ k,k≠190532 → f.indices k=a.indices k) ∧ ∀ k,k∉[190530,190531,190533,190368] → f.registers k=a.registers k:=by
  cases h with
  | zero=>
    refine ⟨4,parentRadixState a false,?_,rfl,by decide,?_,?_,rfl,?_,?_⟩
    · simp [setParentRadix,execute,step,pc,level,parentRadixState,Function.update_apply]
    · simp [parentRadixState,radix]
    · simp [parentRadixState,radix]
    · intro k ne;simp [parentRadixState,Function.update_apply,ne]
    · intro k ok;simp at ok;simp [parentRadixState,Function.update_apply,ok]
  | succ h=>
    refine ⟨6,parentRadixState a true,?_,rfl,le_rfl,?_,?_,rfl,?_,?_⟩
    · simp [setParentRadix,execute,step,pc,level,parentRadixState,Function.update_apply]
    · simp [parentRadixState,radix,pow_succ] <;> ring
    · simp [parentRadixState,radix]
    · intro k ne;simp [parentRadixState,Function.update_apply,ne]
    · intro k ok;simp at ok;simp [parentRadixState,Function.update_apply,ok]
def saveParentFlag:Program:=[.indexLiteral 190532 0 1,.indexAdd 190534 190310 190532 2,
   .literal 190530 0 3,.add 190368 190531 190530 4,.halt]
theorem save_parent_flag (a:MachineState) (pc:a.pc=0):
    ∃ f,execute saveParentFlag 4 a=some f ∧ Halted saveParentFlag f ∧ f.indices 190534=a.indices 190310 ∧
      f.registers 190368=a.registers 190531 ∧ f.memory=a.memory ∧
      (∀ k,k≠190534 → k≠190532 → f.indices k=a.indices k) ∧ ∀ k,k≠190530 → k≠190368 → f.registers k=a.registers k:=by
  let f:MachineState:={a with pc:=4,indices:=Function.update (Function.update a.indices 190532 0) 190534 (a.indices 190310),registers:=Function.update (Function.update a.registers 190530 0) 190368 (a.registers 190531)}
  refine ⟨f,?_,rfl,?_,?_,rfl,?_,?_⟩
  · simp [execute,step,saveParentFlag,f,pc,Function.update_apply]
  · simp [f]
  · simp [f]
  · intro k q r;simp [f,Function.update_apply,q,r]
  · intro k q r;simp [f,Function.update_apply,q,r]
end NLARootBatch.MomentGeometry
end
