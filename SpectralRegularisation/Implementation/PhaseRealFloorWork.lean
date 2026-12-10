module

public import SpectralRegularisation

@[expose] public section

/-! A fixed bounded-real floor primitive for fast trial exclusions. The ordinary
Nat bound is encoded by one charged instruction; the descending field-bit loop
computes an index, without a floor or integer-quotient opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseRealFloor
open DeterministicSpectralRegularisation NLANaturalDecoder

def floorProgram : Program := [
  .indexToReal 0 37000 1,
  .literal 1 1 2,.literal 2 2 3,
  .indexLiteral 0 0 4,.indexLiteral 1 0 5,.indexLiteral 2 0 6,
  .indexLiteral 3 1 7,.indexLiteral 4 2 8,
  .branchLT 0 1 11 9,.add 1 1 1 10,.indexAdd 0 0 3 8,
  .copy 0 20 12,
  .indexBranchLT 2 0 13 20,.div 3 1 2 14,.indexMul 1 1 4 15,
  .branchLT 0 3 18 16,.sub 0 0 3 17,.indexAdd 1 1 3 18,
  .copy 1 3 19,.indexSub 0 0 3 12,.halt]

theorem floorProgram_length : floorProgram.length=21 := by decide

def encodedState (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 0 (s.indices 37000:ℝ)}

def readyState (s : MachineState) : MachineState :=
  {widthReady (encodedState s) with pc:=8}

def doubledState (s : MachineState) : MachineState :=
  {widthDoubled s with pc:=8}

def bitReadyState (s : MachineState) : MachineState :=
  {s with pc:=12,registers:=Function.update s.registers 0 (s.registers 20)}

def lowState (s : MachineState) (remaining : ℕ) : MachineState :=
  {lowBit s remaining with pc:=12}

def highState (s : MachineState) (remaining : ℕ) : MachineState :=
  {highBit s remaining with pc:=12}

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute floorProgram 8 s=some (readyState s) := by
  simp [execute,step,floorProgram,hpc,readyState,encodedState,widthReady]

theorem double_execute (s : MachineState) (hpc : s.pc=8)
    (hOne : s.indices 3=1) (hNeed : ¬s.registers 0<s.registers 1) :
    execute floorProgram 3 s=some (doubledState s) := by
  simp [execute,step,floorProgram,hpc,hOne,hNeed,doubledState,widthDoubled]

theorem bridge_execute (s : MachineState) (hpc : s.pc=11) :
    execute floorProgram 1 s=some (bitReadyState s) := by
  simp [execute,step,floorProgram,hpc,bitReadyState]

theorem low_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc=12)
    (hFuel : s.indices 0=remaining+1) (hZero : s.indices 2=0)
    (hOne : s.indices 3=1) (hTwo : s.indices 4=2) (hRealTwo : s.registers 2=2)
    (hLow : s.registers 0<s.registers 1/2) :
    execute floorProgram 6 s=some (lowState s remaining) := by
  simp [execute,step,floorProgram,hpc,hFuel,hZero,hOne,hTwo,hRealTwo,hLow,
    lowState,lowBit,Nat.mul_comm,Function.update_idem]

theorem high_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc=12)
    (hFuel : s.indices 0=remaining+1) (hZero : s.indices 2=0)
    (hOne : s.indices 3=1) (hTwo : s.indices 4=2) (hRealTwo : s.registers 2=2)
    (hHigh : ¬s.registers 0<s.registers 1/2) :
    execute floorProgram 8 s=some (highState s remaining) := by
  simp [execute,step,floorProgram,hpc,hFuel,hZero,hOne,hTwo,hRealTwo,hHigh,
    highState,highBit,Nat.mul_comm,Function.update_idem]

structure RealBitData (x : ℝ) (initial : MachineState) (remaining : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends CommonData initial indices registers memory where
  fuel : indices 0=remaining
  width : registers 1=(2:ℝ)^remaining
  reconstruction : x=(indices 1:ℝ)*registers 1+registers 0
  lower : 0≤registers 0
  upper : registers 0<(2:ℝ)^remaining

abbrev RealBitInv (x : ℝ) (initial : MachineState) (remaining : ℕ)
    (s : MachineState) : Prop := RealBitData x initial remaining s.indices s.registers s.memory

theorem half_width (remaining : ℕ) (s : MachineState)
    (h : s.registers 1=(2:ℝ)^(remaining+1)) :
    s.registers 1/2=(2:ℝ)^remaining := by
  rw [h,pow_succ]
  ring

theorem low_invariant (x : ℝ) (remaining : ℕ) (initial s : MachineState)
    (h : RealBitInv x initial (remaining+1) s)
    (hLow : s.registers 0<s.registers 1/2) :
    RealBitInv x initial remaining (lowState s remaining) := by
  have hc : Common initial (lowState s remaining) := by
    apply common_transfer initial s _ h.toCommonData
    · intro i hi
      simp [lowState,lowBit,Function.update_of_ne (by omega : i≠0),
        Function.update_of_ne (by omega : i≠1)]
    · intro i hi
      rcases hi with rfl|hi
      · simp [lowState,lowBit]
      · simp [lowState,lowBit,Function.update_of_ne (by omega : i≠1),
          Function.update_of_ne (by omega : i≠3)]
    · rfl
  have hw:=half_width remaining s h.width
  have hr : x=(s.indices 1:ℝ)*(2:ℝ)^(remaining+1)+s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hm:=msb_low_step x (s.registers 0) (s.indices 1) remaining hr h.lower (by simpa only [hw] using hLow)
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · simp [lowState,lowBit]
  · simpa [lowState,lowBit] using hw
  · simpa [lowState,lowBit,hw,Nat.mul_comm] using hm.1
  · simpa [lowState,lowBit] using hm.2.1
  · simpa [lowState,lowBit] using hm.2.2

theorem high_invariant (x : ℝ) (remaining : ℕ) (initial s : MachineState)
    (h : RealBitInv x initial (remaining+1) s)
    (hHigh : ¬s.registers 0<s.registers 1/2) :
    RealBitInv x initial remaining (highState s remaining) := by
  have hc : Common initial (highState s remaining) := by
    apply common_transfer initial s _ h.toCommonData
    · intro i hi
      simp [highState,highBit,Function.update_of_ne (by omega : i≠0),
        Function.update_of_ne (by omega : i≠1)]
    · intro i hi
      rcases hi with rfl|hi
      · simp [highState,highBit]
      · simp [highState,highBit,Function.update_of_ne (by omega : i≠0),
          Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠3)]
    · rfl
  have hw:=half_width remaining s h.width
  have hr : x=(s.indices 1:ℝ)*(2:ℝ)^(remaining+1)+s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hm:=msb_high_step x (s.registers 0) (s.indices 1) remaining hr h.upper
    (by simpa only [hw] using le_of_not_gt hHigh)
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · simp [highState,highBit]
  · simpa [highState,highBit] using hw
  · simpa [highState,highBit,hw,Nat.mul_comm] using hm.1
  · simpa [highState,highBit,hw] using hm.2.1
  · simpa [highState,highBit,hw] using hm.2.2

end NLAPhaseRealFloor
