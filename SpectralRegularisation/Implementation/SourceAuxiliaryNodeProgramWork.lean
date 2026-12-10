module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryNodeProgram
open DeterministicSpectralRegularisation

/-- Ordinary count0, offset real8 and destination17. Every division uses the
actually converted count; a zero count exits before any division is executed. -/
def nodeProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.literal 1 0 3,.indexToReal 7 0 4,
  .indexBranchLT 1 0 5 13,.indexToReal 0 1 6,.div 0 0 7 7,.add 0 0 8 8,
  .write 17 0 9,.indexAdd 17 17 2 10,.write 17 1 11,.indexAdd 17 17 2 12,
  .indexAdd 1 1 2 4,.halt]

def nodeWord (n : ℕ) (offset : ℝ) (word : ℕ) : ℝ :=
  if word%2=0 then offset+(word/2:ℕ)/(n:ℝ) else 0

theorem nodeWord_even (n j : ℕ) (offset : ℝ) : nodeWord n offset (2*j)=offset+(j:ℝ)/(n:ℝ) := by
  have hm : (2*j)%2=0 := by omega
  have hd : (2*j)/2=j := by omega
  simp only [nodeWord,hm,ite_true,hd]

theorem nodeWord_odd (n j : ℕ) (offset : ℝ) : nodeWord n offset (2*j+1)=0 := by
  have hm : (2*j+1)%2=1 := by omega
  simp only [nodeWord,hm,one_ne_zero,ite_false]

def roundState (s : MachineState) : MachineState :=
  let ratio : ℝ := (s.indices 1:ℕ)/s.registers 7
  let value := ratio+s.registers 8
  {s with
    pc:=12
    indices:=Function.update (Function.update s.indices 17 (s.indices 17+1)) 17 (s.indices 17+1+1)
    registers:=Function.update (Function.update (Function.update s.registers 0 (s.indices 1:ℕ)) 0 ratio) 0 value
    memory:=Function.update (Function.update s.memory (s.indices 17) value) (s.indices 17+1) 0}

theorem node_body (s : MachineState) (hpc : s.pc=5) (hOne : s.indices 2=1)
    (hZero : s.registers 1=0) (hNonzero : s.registers 7≠0) :
    execute nodeProgram 7 s=some (roundState s) := by
  simp [execute,step,nodeProgram,hpc,hOne,hZero,hNonzero,roundState]

structure Invariant (original : ℕ → ℝ) (destination n : ℕ) (offset : ℝ) (j : ℕ) (s : MachineState) : Prop where
  pointer : s.indices 17=destination+2*j
  zero : s.registers 1=0
  denominator : s.registers 7=(n:ℝ)
  offset_eq : s.registers 8=offset
  memory_eq : s.memory=memoryBlockWrite original destination (2*j) (nodeWord n offset)

theorem round_invariant (original : ℕ → ℝ) (destination n j : ℕ) (offset : ℝ) (s : MachineState)
    (hCounter : s.indices 1=j) (hOne : s.indices 2=1)
    (h : Invariant original destination n offset j s) :
    Invariant original destination n offset (j+1) (countedLoopBump (roundState s) 1 2 4) := by
  constructor
  · simp [countedLoopBump,roundState,h.pointer]
    omega
  · simpa [countedLoopBump,roundState] using h.zero
  · simpa [countedLoopBump,roundState] using h.denominator
  · simpa [countedLoopBump,roundState] using h.offset_eq
  · change Function.update (Function.update s.memory (s.indices 17)
      (((s.indices 1:ℕ):ℝ)/s.registers 7+s.registers 8)) (s.indices 17+1) 0=_
    rw [h.memory_eq,h.pointer,hCounter,h.denominator,h.offset_eq]
    have hTwice : 2*(j+1)=2*j+1+1 := by omega
    rw [hTwice,memoryBlockWrite_succ,memoryBlockWrite_succ,nodeWord_even,nodeWord_odd]
    congr 2 <;> ring

theorem nodeProgram_index_writes : programIndexWritesBelow nodeProgram 18 := by
  unfold programIndexWritesBelow
  decide

theorem nodeProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow nodeProgram 8 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination
  decide

end NLASourceAuxiliaryNodeProgram
