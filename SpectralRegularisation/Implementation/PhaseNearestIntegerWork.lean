module

public import SpectralRegularisation.Implementation.PhaseRealFloorCallerWork
public import SpectralRegularisation.Implementation.PhaseNearestCellWork

@[expose] public section

/-! A fixed comparison/field/index program, including endpoint clamping.
The returned integer is computed; no integer-rounding opcode is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseNearestInteger
open DeterministicSpectralRegularisation NLAPhaseRealFloor NLAPhaseRealFloorCaller
open NLAPhaseNearestCell

def nearestPrefix : Program := [
  .copy 22 20 1,.literal 4 0 2,.branchLT 20 4 30 3,
  .indexToReal 4 37000 4,.branchLT 4 20 31 5,
  .literal 5 1 6,.literal 6 2 7,.div 5 5 6 8,.add 20 20 5 9]

def nearestSuffix : Program := [
  .indexLiteral 1 0 34,.indexLiteral 2 0 32,.indexAdd 1 37000 2 34,
  .halt,.copy 20 22 35,.halt]

def nearestProgram : Program := embedProgram nearestPrefix floorProgram nearestSuffix (.copy 20 22 35)

theorem nearestProgram_length : nearestProgram.length=36 := by decide

def zeroState (s : MachineState) : MachineState :=
  {s with
    pc:=35
    indices:=Function.update s.indices 1 0
    registers:=Function.update (Function.update s.registers 22 (s.registers 20)) 4 0}

def upperState (s : MachineState) : MachineState :=
  {s with
    pc:=35
    indices:=Function.update (Function.update s.indices 2 0) 1 (s.indices 37000)
    registers:=Function.update (Function.update s.registers 22 (s.registers 20)) 4 (s.indices 37000:ℝ)}

def readyState (s : MachineState) : MachineState :=
  {s with
    pc:=9
    registers:=Function.update (Function.update (Function.update (Function.update (Function.update (Function.update s.registers 22 (s.registers 20)) 4 (s.indices 37000:ℝ)) 5 1) 6 2) 5 (1/2)) 20 (s.registers 20+1/2)}

def restoredState (s : MachineState) : MachineState :=
  {s with pc:=35,registers:=Function.update s.registers 20 (s.registers 22)}

theorem zero_execute (s : MachineState) (hpc : s.pc=0) (hx : s.registers 20<0) :
    execute nearestProgram 5 s=some (zeroState s) := by
  simp [execute,step,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,hpc,hx,
    zeroState,Function.update_idem]

theorem upper_execute (s : MachineState) (hpc : s.pc=0)
    (hlo : ¬s.registers 20<0) (hhi : (s.indices 37000:ℝ)<s.registers 20) :
    execute nearestProgram 8 s=some (upperState s) := by
  simp [execute,step,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,hpc,hlo,hhi,
    upperState,Function.update_idem]

theorem ready_execute (s : MachineState) (hpc : s.pc=0)
    (hlo : ¬s.registers 20<0) (hhi : ¬(s.indices 37000:ℝ)<s.registers 20) :
    execute nearestProgram 9 s=some (readyState s) := by
  norm_num [execute,step,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,hpc,hlo,hhi,
    readyState,Function.update_idem]

theorem restore_execute (s : MachineState) (hpc : s.pc=29) :
    execute nearestProgram 1 s=some (restoredState s) := by
  simp [execute,step,nearestProgram,embedProgram,relocateInstruction,nearestPrefix,nearestSuffix,floorProgram,hpc,restoredState]

theorem nearestProgram_correct (M : ℕ) (x : ℝ) (s : MachineState)
    (hpc : s.pc=0) (hM : s.indices 37000=M) (hx : s.registers 20=x) :
    ∃ ticks final q, execute nearestProgram ticks s=some final ∧ Halted nearestProgram final ∧
      final.pc=35 ∧ ticks≤11*Nat.clog 2 (M+1)+21 ∧ final.indices 1=q ∧ q≤M ∧
      (∀ j : ℕ, j≤M → |x-(q:ℝ)|≤|x-(j:ℝ)|) ∧
      final.registers 20=x ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ, 23 ≤ i → final.registers i=s.registers i) := by
  by_cases hneg : x<0
  · refine ⟨5,zeroState s,0,?_,?_,rfl,by omega,?_,by omega,?_,?_,rfl,?_,?_⟩
    · exact zero_execute s hpc (by simpa only [hx] using hneg)
    · simp [Halted,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,zeroState]
    · simp [zeroState]
    · intro j hj
      simpa only [Nat.cast_zero] using zero_nearest x (le_of_lt hneg) j
    · simpa [zeroState] using hx
    · intro i hi; simp [zeroState,Function.update_of_ne (by omega : i≠1)]
    · intro i hi
      simp [zeroState,Function.update_of_ne (by omega : i≠4),Function.update_of_ne (by omega : i≠22)]
  by_cases hupper : (M:ℝ)<x
  · refine ⟨8,upperState s,M,?_,?_,rfl,by omega,?_,le_rfl,?_,?_,rfl,?_,?_⟩
    · exact upper_execute s hpc (by simpa only [hx] using hneg) (by simpa only [hM,hx] using hupper)
    · simp [Halted,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,upperState]
    · simp [upperState,hM]
    · exact upper_nearest M x (le_of_lt hupper)
    · simpa [upperState] using hx
    · intro i hi
      simp [upperState,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2)]
    · intro i hi
      simp [upperState,Function.update_of_ne (by omega : i≠4),Function.update_of_ne (by omega : i≠22)]
  have hready:=ready_execute s hpc (by simpa only [hx] using hneg) (by simpa only [hM,hx] using hupper)
  have hy : 0≤x+1/2 := by linarith [le_of_not_gt hneg]
  have hyUpper : x+1/2<(M+1:ℕ) := by push_cast; linarith [le_of_not_gt hupper]
  obtain ⟨t,f,q,he,hs,hpf,ht,hq,hqM,hlo,hhi,hm,hi,hr⟩:=
    floorProgram_in_caller nearestPrefix nearestSuffix (.copy 20 22 35) M (x+1/2) (readyState s)
      rfl hM (by simp [readyState,hx]) hy hyUpper
  have hp : f.pc=29 := by simpa [nearestPrefix] using hpf
  have hf22 : f.registers 22=x := by
    have h:=hr 22 (by omega)
    simpa [readyState,hx] using h
  refine ⟨9+t+1,restoredState f,q,?_,?_,rfl,by omega,hq,hqM,?_,?_,hm,hi,?_⟩
  · rw [execute_add,execute_add,hready,Option.bind_some]
    change execute nearestProgram t (readyState s) >>= (execute nearestProgram 1)=some (restoredState f)
    have he' : execute nearestProgram t (readyState s)=some f := he
    rw [he']
    change execute nearestProgram 1 f=some (restoredState f)
    exact restore_execute f hp
  · simp [Halted,nearestProgram,embedProgram,nearestPrefix,nearestSuffix,floorProgram,restoredState]
  · intro j hj; exact nearest_of_half_cell x q hlo hhi j
  · simpa [restoredState] using hf22
  · intro i h23
    have h:=hr i (by omega)
    simpa [restoredState,readyState,Function.update_of_ne (by omega : i≠20),
      Function.update_of_ne (by omega : i≠22),Function.update_of_ne (by omega : i≠4),
      Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠6)] using h

end NLAPhaseNearestInteger
