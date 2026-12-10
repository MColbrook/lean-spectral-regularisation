module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeProgramWork

@[expose] public section

/-! Exact charged local setup/store states for the Vandermonde producer. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeState
open DeterministicSpectralRegularisation NLASeedDescendingVandermondeProgram
  NLAComplexSelectionMemory

def setupState (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update
      (Function.update s.indices 98190 0) 98191 1) 98192 2) 98100 0}

def rowState (s : MachineState) : MachineState :=
  {s with
    pc:=3
    indices:=Function.update (Function.update s.indices 98101 0)
      1120 (s.indices 98000-1-s.indices 98100)}

def entryState (s : MachineState) : MachineState :=
  let p:=s.indices 98001+2*s.indices 98101
  let q:=s.indices 98002+(s.indices 98100*s.indices 98000+s.indices 98101)*2
  let ix:=Function.update s.indices 98102 p
  let ix:=Function.update ix 98103 (p+1)
  let ix:=Function.update ix 98104 q
  let ix:=Function.update ix 98105 (q+1)
  {s with
    pc:=10
    indices:=ix
    registers:=Function.update (Function.update s.registers 5 (s.memory p)) 7 (s.memory (p+1))}

def storeState (s : MachineState) : MachineState :=
  {s with
    pc:=3
    indices:=Function.update s.indices 98101 (s.indices 98101+1)
    memory:=Function.update (Function.update s.memory (s.indices 98104) (s.registers 4))
      (s.indices 98105) (s.registers 6)}

def advanced (s : MachineState) : MachineState :=
  {s with
    pc:=1
    indices:=Function.update s.indices 98100 (s.indices 98100+1)}

def fixedIndices : List ℕ := [98000,98001,98002,98190,98191,98192]

structure Parameters (n nodes output : ℕ) (s : MachineState) : Prop where
  count : s.indices 98000=n
  nodes : s.indices 98001=nodes
  outputWord : s.indices 98002=output
  zero : s.indices 98190=0
  one : s.indices 98191=1
  two : s.indices 98192=2

theorem setup_execution (s : MachineState) (hp : s.pc=0) :
    execute setup 4 s=some (setupState s) ∧ Halted setup (setupState s) := by
  simp [execute,step,setup,setupState,hp,Halted]

theorem row_execution (s : MachineState) (hp : s.pc=0) (ho : s.indices 98191=1) :
    execute rowSetup 3 s=some (rowState s) ∧ Halted rowSetup (rowState s) := by
  simp [execute,step,rowSetup,rowState,hp,ho,Halted]

theorem entry_execution (s : MachineState) (hp : s.pc=0)
    (ho : s.indices 98191=1) (ht : s.indices 98192=2) :
    execute entrySetup 10 s=some (entryState s) ∧ Halted entrySetup (entryState s) := by
  simp [execute,step,entrySetup,entryState,hp,ho,ht,Halted]

theorem store_execution (s : MachineState) (hp : s.pc=0) (ho : s.indices 98191=1) :
    execute store 3 s=some (storeState s) ∧ Halted store (storeState s) := by
  simp [execute,step,store,storeState,hp,ho,Halted]

theorem advance_execution (s : MachineState) (hp : s.pc=0) (ho : s.indices 98191=1) :
    execute advance 1 s=some (advanced s) ∧ Halted advance (advanced s) := by
  simp [execute,step,advance,advanced,hp,ho,Halted]

theorem Parameters.transfer {n nodes output : ℕ} {s t : MachineState}
    (h : Parameters n nodes output s)
    (hi : ∀ i,i ∈ fixedIndices → t.indices i=s.indices i) :
    Parameters n nodes output t := by
  refine ⟨(hi _ (by simp [fixedIndices])).trans h.count,
    (hi _ (by simp [fixedIndices])).trans h.nodes,
    (hi _ (by simp [fixedIndices])).trans h.outputWord,
    (hi _ (by simp [fixedIndices])).trans h.zero,
    (hi _ (by simp [fixedIndices])).trans h.one,
    (hi _ (by simp [fixedIndices])).trans h.two⟩

theorem Parameters.pc_transfer {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) (pc : ℕ) :
    Parameters n nodes output {s with pc:=pc} :=
  ⟨h.count,h.nodes,h.outputWord,h.zero,h.one,h.two⟩

theorem Parameters.call_transfer {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) (b next : ℕ) :
    Parameters n nodes output (callResult b next s) :=
  ⟨h.count,h.nodes,h.outputWord,h.zero,h.one,h.two⟩

theorem setup_parameters (s : MachineState) :
    Parameters (s.indices 98000) (s.indices 98001) (s.indices 98002) (setupState s) := by
  constructor <;> simp [setupState]

theorem row_parameters {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) : Parameters n nodes output (rowState s) := by
  apply h.transfer
  intro i hi
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rowState]

theorem entry_parameters {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) : Parameters n nodes output (entryState s) := by
  apply h.transfer
  intro i hi
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [entryState]

theorem store_parameters {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) : Parameters n nodes output (storeState s) := by
  apply h.transfer
  intro i hi
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [storeState]

theorem advance_parameters {n nodes output : ℕ} {s : MachineState}
    (h : Parameters n nodes output s) : Parameters n nodes output (advanced s) := by
  apply h.transfer
  intro i hi
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [advanced]

theorem entry_values (s : MachineState) :
    NLAComplexIntegerPower.inputValue (entryState s)=
      word s.memory (s.indices 98001) (s.indices 98101) ∧
    (entryState s).indices 98104=s.indices 98002+2*(s.indices 98100*s.indices 98000+s.indices 98101) ∧
    (entryState s).indices 98105=s.indices 98002+2*(s.indices 98100*s.indices 98000+s.indices 98101)+1 ∧
    (entryState s).indices 98100=s.indices 98100 ∧
    (entryState s).indices 98101=s.indices 98101 ∧
    (entryState s).indices 1120=s.indices 1120 ∧
    (entryState s).memory=s.memory := by
  simp [entryState,NLAComplexIntegerPower.inputValue,word,Nat.mul_comm]

theorem store_memory (s : MachineState) (output t : ℕ)
    (hp : s.indices 98104=output+2*t) (hq : s.indices 98105=output+2*t+1) :
    (storeState s).memory=putWord s.memory output t (NLAComplexIntegerPower.accumulatorValue s) := by
  simp [storeState,putWord,NLAComplexIntegerPower.accumulatorValue,hp,hq]

end NLASeedDescendingVandermondeState
end
