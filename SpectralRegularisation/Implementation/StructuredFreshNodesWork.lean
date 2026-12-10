module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredFreshNodes
open DeterministicSpectralRegularisation

/-- Count0 and first appended label14 are ordinary Nat inputs; pointer17 names
the ordinary interleaved output. Every appended node is the real number17+i. -/
def tailProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.literal 1 0 3,.literal 4 17 4,
  .indexBranchLT 1 0 5 13,.indexAdd 6 14 1 6,.indexToReal 0 6 7,.add 0 0 4 8,
  .write 17 0 9,.indexAdd 17 17 2 10,.write 17 1 11,.indexAdd 17 17 2 12,
  .indexAdd 1 1 2 4,.halt]

def tailWord (start word : ℕ) : ℝ :=
  if word%2=0 then (17:ℝ)+(start+word/2:ℕ) else 0

theorem tailWord_even (start j : ℕ) : tailWord start (2*j)=(17:ℝ)+(start+j:ℕ) := by
  have hm : (2*j)%2=0 := by omega
  have hd : (2*j)/2=j := by omega
  simp only [tailWord,hm,ite_true,hd]

theorem tailWord_odd (start j : ℕ) : tailWord start (2*j+1)=0 := by
  have hm : (2*j+1)%2=1 := by omega
  simp only [tailWord,hm,one_ne_zero,ite_false]

def roundState (s : MachineState) : MachineState :=
  let value : ℝ := (s.indices 14+s.indices 1:ℕ)+17
  {s with
    pc:=12
    indices:=Function.update (Function.update (Function.update s.indices 6 (s.indices 14+s.indices 1))
      17 (s.indices 17+1)) 17 (s.indices 17+1+1)
    registers:=Function.update (Function.update s.registers 0 (s.indices 14+s.indices 1:ℕ)) 0 value
    memory:=Function.update (Function.update s.memory (s.indices 17) value) (s.indices 17+1) 0}

theorem tail_body (s : MachineState) (hpc : s.pc=5) (hOne : s.indices 2=1)
    (hZero : s.registers 1=0) (hSeventeen : s.registers 4=17) :
    execute tailProgram 7 s=some (roundState s) := by
  simp [execute,step,tailProgram,hpc,hOne,hZero,hSeventeen,roundState]

structure Invariant (original : ℕ → ℝ) (destination start j : ℕ) (s : MachineState) : Prop where
  start_eq : s.indices 14=start
  pointer : s.indices 17=destination+2*j
  zero : s.registers 1=0
  seventeen : s.registers 4=17
  memory_eq : s.memory=memoryBlockWrite original destination (2*j) (tailWord start)

theorem round_invariant (original : ℕ → ℝ) (destination start j : ℕ) (s : MachineState)
    (hCounter : s.indices 1=j) (hOne : s.indices 2=1)
    (h : Invariant original destination start j s) :
    Invariant original destination start (j+1) (countedLoopBump (roundState s) 1 2 4) := by
  constructor
  · simpa [countedLoopBump,roundState] using h.start_eq
  · simp [countedLoopBump,roundState,h.pointer]
    omega
  · simpa [countedLoopBump,roundState] using h.zero
  · simpa [countedLoopBump,roundState] using h.seventeen
  · change Function.update (Function.update s.memory (s.indices 17)
        (((s.indices 14+s.indices 1:ℕ):ℝ)+17)) (s.indices 17+1) 0=_
    rw [h.memory_eq,h.pointer,h.start_eq,hCounter]
    have hTwice : 2*(j+1)=2*j+1+1 := by omega
    rw [hTwice,memoryBlockWrite_succ,memoryBlockWrite_succ,tailWord_even,tailWord_odd]
    congr 2 <;> ring

theorem tailProgram_index_writes : programIndexWritesBelow tailProgram 18 := by
  unfold programIndexWritesBelow
  decide

theorem tailProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow tailProgram 5 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination
  decide

end NLAStructuredFreshNodes

