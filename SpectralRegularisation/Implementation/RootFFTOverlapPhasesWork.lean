module

public import SpectralRegularisation.Implementation.RootFFTOverlapProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate

def headerNatState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 65017 0
  let i:=Function.update i 65012 1
  let i:=Function.update i 65015 2
  let i:=Function.update i 65016 (i 65001*i 65015)
  let i:=Function.update i 65015 (i 65016*i 65015)
  let i:=Function.update i 65011 (i 65000-i 65012)
  let i:=Function.update i 65010 0
  let i:=Function.update i 0 (i 65000*i 65001)
  let i:=Function.update i 16 (i 65003+i 65017)
  {s with pc:=9,indices:=i}

def headerRealState (s : MachineState) : MachineState :=
  {s with
    pc:=11
    registers:=Function.update (Function.update s.registers 8 0) 9 0}

def headerReady (s : MachineState) : MachineState := headerRealState (headerNatState s)

def scalarReady (s : MachineState) : MachineState :=
  {s with
    pc:=4
    registers:=Function.update (Function.update (Function.update (Function.update
      s.registers 0 (s.indices 65000:ℝ)) 1 1)
      8 (1/(s.indices 65000:ℝ))) 9 0}

theorem header_nat_execute (s : MachineState) (hp : s.pc=0) :
    execute headerProgram 9 s=some (headerNatState s) := by
  simp [execute,step,headerProgram,headerNatState,hp]

theorem header_real_execute (s : MachineState) (hp : s.pc=9) :
    execute headerProgram 2 s=some (headerRealState s) := by
  simp [execute,step,headerProgram,headerRealState,hp]

theorem header_execute (s : MachineState) (hp : s.pc=0) :
    execute headerProgram 11 s=some (headerReady s) := by
  rw [show 11=9+2 by decide,execute_add,header_nat_execute s hp,Option.bind_some]
  exact header_real_execute _ rfl

theorem header_halted (s : MachineState) : Halted headerProgram (headerReady s) := rfl

theorem scalar_execute (s : MachineState) (hp : s.pc=0) (hL : 0 < s.indices 65000) :
    execute scalarProgram 4 s=some (scalarReady s) := by
  have hnz : (s.indices 65000:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hL)
  simp [execute,step,scalarProgram,scalarReady,hp,hnz]

theorem scalar_halted (s : MachineState) : Halted scalarProgram (scalarReady s) := rfl

theorem scalar_value (s : MachineState) :
    inputValue (scalarReady s)=(s.indices 65000:ℂ)⁻¹ := by
  change Complex.ofReal (1/(s.indices 65000:ℝ))=(s.indices 65000:ℂ)⁻¹
  push_cast
  rw [one_div]

theorem scalar_indices (s : MachineState) : (scalarReady s).indices=s.indices := rfl
theorem scalar_memory (s : MachineState) : (scalarReady s).memory=s.memory := rfl

end NLARootFFTOverlapDecoder
end
