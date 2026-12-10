module

public import SpectralRegularisation.Implementation.RootBatchAllocateTargetSumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAZeroWordArray

/-- Direct description of all machine words during the zero-fill loop.
It uses only entry data and the length of the prefix already written. -/
def zeroPrefixState (s : MachineState) (base j : ℕ) : MachineState:=
  {s with
    pc:=4
    registers:=Function.update s.registers 0 0
    indices:=Function.update (Function.update (Function.update s.indices 1 j) 2 1) 3 (base+j)
    memory:=memoryBlockWrite s.memory base j (fun _=>0)}

theorem zero_prefix_step (s : MachineState) (base j : ℕ) (more : j<s.indices 0) :
    execute zeroProgram 4 (zeroPrefixState s base j)=some (zeroPrefixState s base (j+1)) :=by
  have next : base+j+1=base+(j+1):=by omega
  simp [execute,step,zeroProgram,zeroPrefixState,more,memoryBlockWrite_succ,next]
  all_goals first | rfl | funext i;by_cases h₁ : i=1 <;> by_cases h₂ : i=2 <;> by_cases h₃ : i=3 <;> simp_all [Function.update_of_ne]

theorem zero_prefix_exec (s : MachineState) (base j : ℕ) (le : j≤s.indices 0) :
    execute zeroProgram (4*j) (zeroPrefixState s base 0)=some (zeroPrefixState s base j) :=by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,execute_add,ih (by omega),Option.bind_some]
    exact zero_prefix_step s base j (by omega)

def allocationInput (a : MachineState) : MachineState:={run allocateSumArgs a with pc:=0}
def allocatedTarget (a : MachineState) : MachineState:=
  {zeroPrefixState (allocationInput a) (a.indices 31) (2*a.indices 0) with pc:=0}

/-- The initializer reaches the explicit register and memory image
used by the directory predicates, in exactly 8N+16 machine steps. -/
theorem allocate_target_exact (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute allocateTargetSum (8*a.indices 0+16) a=some f ∧ Halted allocateTargetSum f ∧
      ({f with pc:=0} : MachineState)=allocatedTarget a :=by
  obtain ⟨setup,hp,_⟩:=NLANaturalIndexCode.program_correct allocateSumArgs a pc
  let s:=allocationInput a
  let k:=2*a.indices 0
  let base:=a.indices 31
  have sz : s.indices 0=k:=by simp [s,k,allocationInput,allocateSumArgs,run,applyAssignment,destination,value,Nat.mul_comm]
  have dest : s.indices 16=base:=by simp [s,base,allocationInput,allocateSumArgs,run,applyAssignment,destination,value]
  have ready:=readyZero_execute s base rfl dest
  have start : readyZero s base=zeroPrefixState s base 0:=by simp [readyZero,zeroPrefixState,memoryBlockWrite_zero]
  rw [start] at ready
  have loop:=zero_prefix_exec s base k sz.ge
  have stop : execute zeroProgram 1 (zeroPrefixState s base k)=some ({zeroPrefixState s base k with pc:=8} : MachineState):=by
    simp [execute,step,zeroProgram,zeroPrefixState,sz]
  have halt : Halted zeroProgram ({zeroPrefixState s base k with pc:=8} : MachineState):=rfl
  have go : execute zeroProgram (4+(4*k+1)) s=some ({zeroPrefixState s base k with pc:=8} : MachineState):=by
    rw [execute_add,ready,Option.bind_some,execute_add,loop,Option.bind_some,stop]
  have chain:=execute_sequence _ _ _ _ _ _ _ setup hp go
  have tm : allocateSumArgs.length+1+(4+(4*k+1))=8*a.indices 0+16:=by change 10+1+(4+(4*(2*a.indices 0)+1))=_;omega
  rw [tm] at chain;exact ⟨_,chain,halted_sequence _ _ _ halt,rfl⟩
end NLARootBatch.Packed
end
