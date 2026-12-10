module

public import SpectralRegularisation.Implementation.AnnulusQuerySetupWork
public import SpectralRegularisation.Implementation.SmallAnnulusShellWork

@[expose] public section

/-! Actual bounded-degree offset-call preparation. The first program saves
the computed mean and first shell's upper endpoint; the second uses those
saved words after the first offset query. Both restore the ordinary query
metadata from its actual cache. There is no new runtime primitive. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusOffset
open DeterministicSpectralRegularisation NLAAnnulusQuerySetup

def realOffsetProgram : Program := [
  .copy 4700 4600 1,.copy 4701 4601 2,.copy 4702 1 3,
  .literal 4703 2 4,.mul 4703 4703 4702 5,
  .add 0 4700 4703 6,.copy 1 4701 7,
  .indexLiteral 4804 0 8,.indexAdd 0 4600 4804 9,
  .indexAdd 15 4601 4804 10,.indexAdd 17 4602 4804 11,
  .indexAdd 197 4603 4804 12,.halt]

def realOffsetState (s : MachineState) : MachineState :=
  {s with
    pc:=12
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers
        4700 (s.registers 4600)) 4701 (s.registers 4601)) 4702 (s.registers 1))
        4703 (2*s.registers 1)) 0 (s.registers 4600+2*s.registers 1)) 1 (s.registers 4601)
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 4804 0) 0 (s.indices 4600)) 15 (s.indices 4601))
        17 (s.indices 4602)) 197 (s.indices 4603)}

def imaginaryOffsetProgram : Program := [
  .literal 4703 2 1,.mul 4703 4703 4702 2,
  .copy 0 4700 3,.add 1 4701 4703 4,
  .indexLiteral 4804 0 5,.indexAdd 0 4600 4804 6,
  .indexAdd 15 4601 4804 7,.indexAdd 17 4602 4804 8,
  .indexAdd 197 4603 4804 9,.halt]

def imaginaryOffsetState (s : MachineState) : MachineState :=
  {s with
    pc:=9
    registers:=Function.update (Function.update (Function.update s.registers
      4703 (2*s.registers 4702)) 0 (s.registers 4700)) 1 (s.registers 4701+2*s.registers 4702)
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 4804 0) 0 (s.indices 4600)) 15 (s.indices 4601))
        17 (s.indices 4602)) 197 (s.indices 4603)}

theorem realOffsetProgram_length : realOffsetProgram.length=13 := by decide

theorem imaginaryOffsetProgram_length : imaginaryOffsetProgram.length=10 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem realOffsetProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute realOffsetProgram 12 s=some (realOffsetState s) ∧
      Halted realOffsetProgram (realOffsetState s) := by
  constructor
  · simp (config := {maxSteps:=1000000}) [execute,step,realOffsetProgram,realOffsetState,hpc]
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem imaginaryOffsetProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute imaginaryOffsetProgram 9 s=some (imaginaryOffsetState s) ∧
      Halted imaginaryOffsetProgram (imaginaryOffsetState s) := by
  constructor
  · simp (config := {maxSteps:=1000000}) [execute,step,imaginaryOffsetProgram,imaginaryOffsetState,hpc]
  · rfl

theorem realOffsetState_values (m source arena B left right : ℕ) (s : MachineState)
    (h : Cache m source arena B left right s) :
    (realOffsetState s).indices 0=m ∧ (realOffsetState s).indices 15=source ∧
      (realOffsetState s).indices 17=arena ∧ (realOffsetState s).indices 197=B ∧
      (⟨(realOffsetState s).registers 0,(realOffsetState s).registers 1⟩ : ℂ)=
        (⟨s.registers 4600,s.registers 4601⟩ : ℂ)+((2*s.registers 1:ℝ):ℂ) ∧
      (realOffsetState s).registers 4700=s.registers 4600 ∧
      (realOffsetState s).registers 4701=s.registers 4601 ∧
      (realOffsetState s).registers 4702=s.registers 1 := by
  simp [realOffsetState,h.degree,h.sourceBase,h.arenaBase,h.precision,Complex.ext_iff]

theorem imaginaryOffsetState_values (m source arena B left right : ℕ) (s : MachineState)
    (h : Cache m source arena B left right s) :
    (imaginaryOffsetState s).indices 0=m ∧ (imaginaryOffsetState s).indices 15=source ∧
      (imaginaryOffsetState s).indices 17=arena ∧ (imaginaryOffsetState s).indices 197=B ∧
      (⟨(imaginaryOffsetState s).registers 0,(imaginaryOffsetState s).registers 1⟩ : ℂ)=
        (⟨s.registers 4700,s.registers 4701⟩ : ℂ)+Complex.I*((2*s.registers 4702:ℝ):ℂ) ∧
      (imaginaryOffsetState s).registers 4700=s.registers 4700 ∧
      (imaginaryOffsetState s).registers 4701=s.registers 4701 ∧
      (imaginaryOffsetState s).registers 4702=s.registers 4702 := by
  simp [imaginaryOffsetState,h.degree,h.sourceBase,h.arenaBase,h.precision,Complex.ext_iff]

theorem realOffsetState_frames (s : MachineState) :
    (realOffsetState s).memory=s.memory ∧
      (∀ i, i≠0 → i≠15 → i≠17 → i≠197 → i≠4804 →
        (realOffsetState s).indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → (i<4700 ∨ 4704 ≤ i) →
        (realOffsetState s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h0 h15 h17 h197 h4804
    simp [realOffsetState,Function.update_of_ne,h0,h15,h17,h197,h4804]
  · intro i hi hOut
    have h0 : i≠0:=by omega
    have h1 : i≠1:=by omega
    have h4700 : i≠4700:=by omega
    have h4701 : i≠4701:=by omega
    have h4702 : i≠4702:=by omega
    have h4703 : i≠4703:=by omega
    simp [realOffsetState,Function.update_of_ne,h0,h1,h4700,h4701,h4702,h4703]

theorem imaginaryOffsetState_frames (s : MachineState) :
    (imaginaryOffsetState s).memory=s.memory ∧
      (∀ i, i≠0 → i≠15 → i≠17 → i≠197 → i≠4804 →
        (imaginaryOffsetState s).indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → i≠4703 → (imaginaryOffsetState s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h0 h15 h17 h197 h4804
    simp [imaginaryOffsetState,Function.update_of_ne,h0,h15,h17,h197,h4804]
  · intro i hi h4703
    have h0 : i≠0:=by omega
    have h1 : i≠1:=by omega
    simp [imaginaryOffsetState,Function.update_of_ne,h0,h1,h4703]

end NLASmallAnnulusOffset
end
