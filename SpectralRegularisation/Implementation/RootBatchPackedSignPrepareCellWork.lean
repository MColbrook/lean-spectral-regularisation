module

public import SpectralRegularisation.Implementation.RootBatchPackedSignQueryWork

@[expose] public section

/-! A charged preprocessing cell for the packed sign tables. Scanning
a column from the last row to the first computes its radix encoding by
Horner's rule, and simultaneously adds the entry to the row bias. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def cell : Program := [
  .indexSub 131046 131046 131047 1,.indexMul 131056 131046 131041 2,
  .indexAdd 131056 131056 131045 3,.indexAdd 131056 131042 131056 4,
  .indexAdd 131057 131043 131046 5,.read 131056 131056 6,.read 131057 131057 7,
  .mul 131040 131040 131041 8,.add 131058 131056 131042 9,.add 131040 131040 131058 10,
  .mul 131058 131042 131056 11,.add 131057 131057 131058 12,.write 131057 131057 13,.halt]

def row (s : MachineState) := s.indices 131046-s.indices 131047
def source (s : MachineState) := s.indices 131042+(row s*s.indices 131041+s.indices 131045)
def biasPtr (s : MachineState) := s.indices 131043+row s
def entry (s : MachineState) := s.memory (source s)
def acc (s : MachineState) := s.registers 131040*s.registers 131041+(entry s+s.registers 131042)
def newBias (s : MachineState) := s.memory (biasPtr s)+s.registers 131042*entry s

def cellState (s : MachineState) : MachineState :=
  let ix := Function.update (Function.update (Function.update (Function.update (Function.update s.indices
    131046 (row s)) 131056 (row s*s.indices 131041)) 131056 (row s*s.indices 131041+s.indices 131045))
    131056 (source s)) 131057 (biasPtr s)
  let t:=entry s
  let rb:=s.memory (biasPtr s)
  let reg := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update s.registers 131056 t) 131057 rb) 131040 (s.registers 131040*s.registers 131041))
    131058 (t+s.registers 131042)) 131040 (acc s)) 131058 (s.registers 131042*t)) 131057 (newBias s)
  ⟨13,reg,ix,Function.update s.memory (biasPtr s) (newBias s)⟩

theorem cell_correct (s : MachineState) (pc : s.pc=0) :
    execute cell 13 s=some (cellState s) ∧ Halted cell (cellState s) ∧
      (cellState s).indices 131046=row s ∧ (cellState s).registers 131040=acc s ∧
      (cellState s).memory=Function.update s.memory (biasPtr s) (newBias s) ∧
      (∀ i,i≠131046 → i≠131056 → i≠131057 → (cellState s).indices i=s.indices i) ∧
      (∀ i,i≠131040 → i≠131056 → i≠131057 → i≠131058 → (cellState s).registers i=s.registers i) := by
  refine ⟨?_,rfl,?_,?_,rfl,?_,?_⟩
  · simp [execute,step,cell,cellState,pc,row,source,biasPtr,entry,acc,newBias]
  · simp [cellState]
  · simp [cellState]
  · intro i h1 h2 h3;simp [cellState,h1,h2,h3]
  · intro i h1 h2 h3 h4;simp [cellState,h1,h2,h3,h4]

end NLARootBatch.Packed.Prepare
end
