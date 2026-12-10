module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantProgramDraftWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Literal full-row swap body. Four original words are read before any store. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def swapFirstAddress (s : MachineState) : ℕ :=
  (s.indices 42620*s.indices 42603+s.indices 42624)*s.indices 42602+s.indices 42605

def swapSecondAddress (s : MachineState) : ℕ :=
  (s.indices 42621*s.indices 42603+s.indices 42624)*s.indices 42602+s.indices 42605

def swapLeftReady (s : MachineState) : MachineState :=
  { s with
    pc := 45
    indices := Function.update (Function.update s.indices 42630 (swapFirstAddress s))
      42631 (swapFirstAddress s+s.indices 42601) }

def swapAddresses (s : MachineState) : MachineState :=
  { swapLeftReady s with
    pc := 50
    indices := Function.update (Function.update (swapLeftReady s).indices 42632 (swapSecondAddress s))
      42633 (swapSecondAddress s+s.indices 42601) }

def swapLoaded (s : MachineState) : MachineState :=
  { swapAddresses s with
    pc := 54
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      4 (s.memory (swapFirstAddress s))) 5 (s.memory (swapFirstAddress s+s.indices 42601)))
      6 (s.memory (swapSecondAddress s))) 7 (s.memory (swapSecondAddress s+s.indices 42601)) }

def swapStored (s : MachineState) : MachineState :=
  { swapLoaded s with
    pc := 58
    memory := Function.update (Function.update (Function.update (Function.update s.memory
      (swapFirstAddress s) (s.memory (swapSecondAddress s)))
      (swapFirstAddress s+s.indices 42601) (s.memory (swapSecondAddress s+s.indices 42601)))
      (swapSecondAddress s) (s.memory (swapFirstAddress s)))
      (swapSecondAddress s+s.indices 42601) (s.memory (swapFirstAddress s+s.indices 42601)) }

def swapBumped (s : MachineState) : MachineState :=
  { swapStored s with
    pc := 39
    indices := Function.update (swapStored s).indices 42624 (s.indices 42624+s.indices 42601) }

theorem swapLeftReady_execute (s : MachineState) (hp : s.pc=40) :
    execute determinantProgram 5 s=some (swapLeftReady s) := by
  simp [execute,step,determinantProgram,hp,swapLeftReady,swapFirstAddress]

theorem swapAddresses_execute (s : MachineState) :
    execute determinantProgram 5 (swapLeftReady s)=some (swapAddresses s) := by
  simp [execute,step,determinantProgram,swapLeftReady,swapAddresses,swapFirstAddress,swapSecondAddress]

theorem swapLoaded_execute (s : MachineState) :
    execute determinantProgram 4 (swapAddresses s)=some (swapLoaded s) := by
  simp [execute,step,determinantProgram,swapLoaded,swapAddresses,swapLeftReady]

theorem swapStored_execute (s : MachineState) :
    execute determinantProgram 4 (swapLoaded s)=some (swapStored s) := by
  simp [execute,step,determinantProgram,swapStored,swapLoaded,swapAddresses,swapLeftReady]

theorem swapBumped_execute (s : MachineState) :
    execute determinantProgram 2 (swapStored s)=some (swapBumped s) := by
  simp [execute,step,determinantProgram,swapBumped,swapStored,swapLoaded,swapAddresses,swapLeftReady]

theorem swapBody_execute (s : MachineState) (hp : s.pc=40) :
    execute determinantProgram 20 s=some (swapBumped s) := by
  rw [show 20=5+(5+(4+(4+2))) from rfl,execute_add,swapLeftReady_execute s hp,Option.bind_some,
    execute_add,swapAddresses_execute s,Option.bind_some,execute_add,swapLoaded_execute s,Option.bind_some,
    execute_add,swapStored_execute s,Option.bind_some]
  exact swapBumped_execute s

theorem swapBody_memory_frame (s : MachineState) (address : ℕ)
    (h1 : address ≠ swapFirstAddress s) (h2 : address ≠ swapFirstAddress s+s.indices 42601)
    (h3 : address ≠ swapSecondAddress s) (h4 : address ≠ swapSecondAddress s+s.indices 42601) :
    (swapBumped s).memory address=s.memory address := by
  simp [swapBumped,swapStored,h1,h2,h3,h4]

theorem swapBody_keeps_small_indices (s : MachineState) (r : ℕ) (hr : r < 42624) :
    (swapBumped s).indices r=s.indices r := by
  simp [swapBumped,swapStored,swapLoaded,swapAddresses,swapLeftReady,show r ≠ 42624 by omega,
    show r ≠ 42630 by omega,show r ≠ 42631 by omega,show r ≠ 42632 by omega,show r ≠ 42633 by omega]

theorem swapBody_counter (s : MachineState) :
    (swapBumped s).indices 42624=s.indices 42624+s.indices 42601 := by simp [swapBumped]

theorem swapBody_keeps_small_reals (s : MachineState) (r : ℕ) (hr : r < 4) :
    (swapBumped s).registers r=s.registers r := by
  simp [swapBumped,swapStored,swapLoaded,show r ≠ 4 by omega,show r ≠ 5 by omega,
    show r ≠ 6 by omega,show r ≠ 7 by omega]

end NLAExactPivotDeterminantDraft
