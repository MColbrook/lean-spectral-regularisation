module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLookupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode

/-- Write a physical sorted key or the first inadmissible key, radix², into
the padded leaf bank. The third word of each record is its original label. -/
def writeHeapLeaf:Program:=[
  .indexAdd 190373 190362 190365 1,.indexAdd 190373 190373 181220 2,.indexBranchLT 181220 114310 3 11,
  .indexLiteral 190374 3 4,.indexMul 190374 190374 181220 5,.indexAdd 190374 114352 190374 6,
  .read 190374 190374 7,.indexAdd 190374 190374 183048 8,.read 190375 190374 9,.mul 190374 190374 190368 10,
  .add 190374 190374 190375 12,.mul 190374 190368 190368 12,.write 190373 190374 13,.halt]

def physicalLeafValue (n ptr:ℕ) (R:ℝ) (mem:ℕ→ℝ) (j:ℕ):ℝ:=
  if j<n then mem (ptr+3*j)*R+mem (ptr+3*j+1) else R*R

def heapLeafState (a:MachineState) (realRow:Bool):MachineState:=
  let j:=a.indices 181220
  let dest:=(a.indices 190362+a.indices 190365)+j
  let ptr:=a.indices 114352+3*j
  let R:=a.registers 190368
  let x:=a.memory ptr
  let y:=a.memory (ptr+a.indices 183048)
  let v:=if realRow then x*R+y else R*R
  let i0:=Function.update (Function.update a.indices 190373 (a.indices 190362+a.indices 190365)) 190373 dest
  let i1:=Function.update (Function.update (Function.update (Function.update i0 190374 3) 190374 (3*j)) 190374 ptr) 190374 (ptr+a.indices 183048)
  let r1:=Function.update (Function.update (Function.update a.registers 190374 x) 190375 y) 190374 (x*R)
  { a with
    pc:=13
    indices:=(if realRow then i1 else i0)
    registers:=Function.update (if realRow then r1 else a.registers) 190374 v
    memory:=Function.update a.memory dest v }

theorem write_heap_leaf (a:MachineState) (pc:a.pc=0) (one:a.indices 183048=1):
    let j:=a.indices 181220
    let B:=a.indices 190362
    let P:=a.indices 190365
    let v:=physicalLeafValue (a.indices 114310) (a.indices 114352) (a.registers 190368) a.memory j
    ∃ t f,execute writeHeapLeaf t a=some f ∧ Halted writeHeapLeaf f ∧ t≤12 ∧
      f.memory=Function.update a.memory (B+P+j) v ∧
      (∀ k,k≠190373 → k≠190374 → f.indices k=a.indices k) ∧
      ∀ k,k≠190374 → k≠190375 → f.registers k=a.registers k:=by
  intro j B P v
  by_cases row:a.indices 181220<a.indices 114310
  · refine ⟨12,heapLeafState a true,?_,rfl,le_rfl,?_,?_,?_⟩
    · simp (config:={maxSteps:=1200000}) [execute,step,writeHeapLeaf,heapLeafState,pc,Function.update_apply,row]
    · simp [heapLeafState,v,physicalLeafValue,B,P,j,row,one]
    · intro k k1 k2;simp [heapLeafState,Function.update_apply,k1,k2]
    · intro k k1 k2;simp [heapLeafState,Function.update_apply,k1,k2]
  · refine ⟨5,heapLeafState a false,?_,rfl,by decide,?_,?_,?_⟩
    · simp (config:={maxSteps:=1200000}) [execute,step,writeHeapLeaf,heapLeafState,pc,Function.update_apply,row]
    · simp [heapLeafState,v,physicalLeafValue,B,P,j,row]
    · intro k k1 k2;simp [heapLeafState,Function.update_apply,k1,k2]
    · intro k k1 k2;simp [heapLeafState,Function.update_apply,k1,k2]
end NLARootBatch.MomentGeometry
end
