module

public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdProgramWork
public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdMathWork

@[expose] public section

/-! Exact read-only scan states and invariants for the physical threshold. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation
open scoped BigOperators

def scanReady (initial : MachineState) : MachineState :=
  {initial with
    pc:=8
    registers:=Function.update initial.registers 0 0
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update initial.indices 110100 2)
        110101 (2*(initial.indices 110000)^2)) 110102 0) 110103 1)
        110104 (initial.indices 110001)) 110105 (initial.indices 110002)}

def scanBody (s : MachineState) : MachineState :=
  let x:=s.memory (s.indices 110104)
  let y:=s.memory (s.indices 110105)
  let regs:=Function.update s.registers 1 x
  let regs:=Function.update regs 2 y
  let regs:=Function.update regs 1 (x*x)
  let regs:=Function.update regs 2 (y*y)
  let regs:=Function.update regs 0 (s.registers 0+x*x)
  let regs:=Function.update regs 0 (s.registers 0+x*x+y*y)
  {s with
    pc:=8
    registers:=regs
    indices:=Function.update (Function.update (Function.update s.indices
      110104 (s.indices 110104+1)) 110105 (s.indices 110105+1)) 110102 (s.indices 110102+1)}

structure ScanInvariant (initial : MachineState) (done : ℕ) (current : MachineState) : Prop where
  count : current.indices 110101=2*(initial.indices 110000)^2
  counter : current.indices 110102=done
  one : current.indices 110103=1
  left : current.indices 110104=initial.indices 110001+done
  right : current.indices 110105=initial.indices 110002+done
  sum : current.registers 0=scanValue initial done
  indices : ∀ i,i<110100 ∨ 110106 ≤ i → current.indices i=initial.indices i
  reals : ∀ r,r≠0 → r≠1 → r≠2 → current.registers r=initial.registers r
  memory : current.memory=initial.memory

theorem scan_setup (initial : MachineState) (hp : initial.pc=0) :
    execute thresholdProgram 8 initial=some (scanReady initial) := by
  simp [execute,step,thresholdProgram,hp,scanReady,pow_two]

theorem scan_ready_invariant (initial : MachineState) : ScanInvariant initial 0 (scanReady initial) := by
  constructor
  · simp [scanReady]
  · simp [scanReady]
  · simp [scanReady]
  · simp [scanReady]
  · simp [scanReady]
  · simp [scanReady,scanValue]
  · intro i hi
    have h0 : i≠110100 := by omega
    have h1 : i≠110101 := by omega
    have h2 : i≠110102 := by omega
    have h3 : i≠110103 := by omega
    have h4 : i≠110104 := by omega
    have h5 : i≠110105 := by omega
    simp [scanReady,Function.update_of_ne h0,Function.update_of_ne h1,
      Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5]
  · intro r hr _ _
    simp [scanReady,Function.update_of_ne hr]
  · rfl

theorem scan_body (s : MachineState) (hp : s.pc=9) (hOne : s.indices 110103=1) :
    execute thresholdProgram 9 s=some (scanBody s) := by
  simp [execute,step,thresholdProgram,hp,hOne,scanBody]

theorem ScanInvariant.next {initial s : MachineState} {done : ℕ} (h : ScanInvariant initial done s) :
    ScanInvariant initial (done+1) (scanBody s) := by
  constructor
  · simpa [scanBody] using h.count
  · simp [scanBody,h.counter]
  · simpa [scanBody] using h.one
  · simp [scanBody,h.left,Nat.add_assoc]
  · simp [scanBody,h.right,Nat.add_assoc]
  · rw [scanValue_succ]
    simp [scanBody,h.sum,h.memory,h.left,h.right,pow_two]
  · intro i hi
    have h0 : i≠110102 := by omega
    have h1 : i≠110104 := by omega
    have h2 : i≠110105 := by omega
    simpa [scanBody,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2] using h.indices i hi
  · intro r h0 h1 h2
    simpa [scanBody,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2] using h.reals r h0 h1 h2
  · exact h.memory

end NLAIndividualCoordinateThreshold
end
