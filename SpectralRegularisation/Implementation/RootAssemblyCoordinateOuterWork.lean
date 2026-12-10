module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateRoundWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace NLARootAssemblyCoordinateOuter
open DeterministicSpectralRegularisation NLARootAssemblyCoordinateRound
open NLARootSeedPhysicalGramParameters

def back : ℕ := 2+round.length
def gate : Program := [.indexBranchLT 150000 92000 1 (back+2),.indexBranchLT 92010 92000 2 (back+2)]
def tail : Program := [.indexAdd 92010 92010 147610 (back+1),.indexAdd 150000 150000 92091 0,.halt]
def loop : Program := embedProgram gate round tail (.copy 0 0 back)

theorem gate_first : loop[0]?=some (.indexBranchLT 150000 92000 1 (back+2)) := by decide
theorem gate_second : loop[1]?=some (.indexBranchLT 92010 92000 2 (back+2)) := by decide
theorem bump_first : loop[back]?=some (.indexAdd 92010 92010 147610 (back+1)) := by decide
theorem bump_second : loop[back+1]?=some (.indexAdd 150000 150000 92091 0) := by decide
theorem exit_slot : loop[back+2]?=some .halt := by decide

def reset (o : MachineState) : MachineState :=
  {o with
    pc := 0
    indices := Function.update (Function.update o.indices 92010 (o.indices 92010+o.indices 147610))
      150000 (o.indices 150000+o.indices 92091)}

theorem stop (s : MachineState) (pc : s.pc=0)
    (h : s.indices 92000≤s.indices 150000 ∨ s.indices 92000≤s.indices 92010) :
    ∃ t≤2,execute loop t s=some {s with pc:=back+2} ∧ Halted loop {s with pc:=back+2} := by
  by_cases hk : s.indices 150000<s.indices 92000
  · have hj : ¬s.indices 92010<s.indices 92000 := by omega
    refine ⟨2,by decide,?_,exit_slot⟩
    simp [execute,step,pc,gate_first,gate_second,hk,hj]
  · refine ⟨1,by decide,?_,exit_slot⟩
    simp [execute,step,pc,gate_first,hk]

/-- The outer loop branches on the physical counts, runs one complete coordinate round,
then increments the accepted-column count by its actual zero/one return flag. -/
theorem iteration (s o : MachineState) (pc : s.pc=0)
    (hk : s.indices 150000<s.indices 92000) (hj : s.indices 92010<s.indices 92000)
    (t : ℕ) (ex : execute round t s=some o) (hh : Halted round o) :
    execute loop (t+5) s=some (reset o) := by
  have enter : execute loop 2 s=some (relocateState gate.length s) := by
    simp [execute,step,pc,gate_first,gate_second,hk,hj,relocateState,gate]
  have run:=embedProgram_execute gate round tail (.copy 0 0 back) t s o ex
  have hit:=embedProgram_halt_target gate round tail (.copy 0 0 back) o hh
  have jump : execute loop 1 (relocateState gate.length o)=some {o with pc:=back} := by
    change loop[gate.length+o.pc]?=some _ at hit
    simp [execute,step,hit,relocateState]
  have bump : execute loop 2 {o with pc:=back}=some (reset o) := by
    simp [execute,step,bump_first,bump_second,reset]
  have e₁:=NLAScalarTrialSelector.execute_trans loop 2 t s _ _ enter run
  have e₂:=NLAScalarTrialSelector.execute_trans loop (2+t) 1 s _ _ e₁ jump
  have e₃:=NLAScalarTrialSelector.execute_trans loop (2+t+1) 2 s _ _ e₂ bump
  convert e₃ using 2 <;> omega

end NLARootAssemblyCoordinateOuter
end
