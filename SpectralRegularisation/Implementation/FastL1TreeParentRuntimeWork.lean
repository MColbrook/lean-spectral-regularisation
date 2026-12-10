module

public import SpectralRegularisation.Implementation.FastL1TreeParentMachineWork

@[expose] public section

/-! Constant actual operation count for parent boundary propagation. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentRuntime
open DeterministicSpectralRegularisation NLAFastL1TreeParentMachine

def sourceFor (s : MachineState) : ℕ:=
  if 0<s.memory (s.indices 114471) then s.indices 114471 else s.indices 114470

def finalState (s : MachineState) : MachineState:=
  written (loaded (selected (readyState s) (sourceFor s)))

theorem parent_execute (s : MachineState) (hp : s.pc=0) :
    execute parentProgram 16 s=some (finalState s) := by
  have hz : (readyState s).indices 114479=0:=by simp [readyState]
  have ho : (selected (readyState s) (sourceFor s)).indices 114478=1:=by
    simp [selected,readyState]
  have ho' : (loaded (selected (readyState s) (sourceFor s))).indices 114478=1:=by
    simpa [loaded] using ho
  have hSelect : execute parentProgram 2 (readyState s)=
      some (selected (readyState s) (sourceFor s)):=by
    by_cases h : 0<s.memory (s.indices 114471)
    · simpa [sourceFor,h,readyState] using select_right_execute (readyState s) rfl hz (by simpa [readyState] using h)
    · simpa [sourceFor,h,readyState] using select_left_execute (readyState s) rfl hz (by simpa [readyState] using h)
  rw [show (16:ℕ)=4+(2+(5+5)) by decide,execute_add,setup_execute s hp,Option.bind_some,
    execute_add,hSelect,Option.bind_some,execute_add,load_execute _ rfl ho,Option.bind_some]
  exact write_execute _ rfl ho'

end NLAFastL1TreeParentRuntime
end
