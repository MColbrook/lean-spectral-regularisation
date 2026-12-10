module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedGatherWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace NLARootAssemblyRetainedScan
open DeterministicSpectralRegularisation NLARootAssemblyRetainedGather

def back := 5+gatherProgram.length
def gate : Program := [
  .indexBranchLT 150014 150010 1 (back+2),.indexMul 149930 150014 150018 2,
  .indexAdd 149930 150016 149930 3,.read 196 149930 4,.branchLT 201 196 (back+1) 5]
def tail : Program := [.indexAdd 150015 150015 150017 (back+1),.indexAdd 150014 150014 150017 0,.halt]
def code : Program := embedProgram gate gatherProgram tail (.copy 0 0 back)

theorem at₀ : code[0]?=some (.indexBranchLT 150014 150010 1 (back+2)) := by decide
theorem at₁ : code[1]?=some (.indexMul 149930 150014 150018 2) := by decide
theorem at₂ : code[2]?=some (.indexAdd 149930 150016 149930 3) := by decide
theorem at₃ : code[3]?=some (.read 196 149930 4) := by decide
theorem at₄ : code[4]?=some (.branchLT 201 196 (back+1) 5) := by decide
theorem at₅ : code[back]?=some (.indexAdd 150015 150015 150017 (back+1)) := by decide
theorem at₆ : code[back+1]?=some (.indexAdd 150014 150014 150017 0) := by decide
theorem at₇ : code[back+2]?=some .halt := by decide

def addr (s : MachineState) := s.indices 150016+s.indices 150014*s.indices 150018
def probe (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update s.indices 149930 (addr s)
    registers := Function.update s.registers 196 (s.memory (addr s))}
def reject (s : MachineState) : MachineState :=
  {s with pc:=0,indices:=Function.update s.indices 150014 (s.indices 150014+s.indices 150017)}
def accept (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update (Function.update s.indices 150015 (s.indices 150015+s.indices 150017))
      150014 (s.indices 150014+s.indices 150017)}

theorem exit_code (s : MachineState) (pc : s.pc=0) (fin : s.indices 150010≤s.indices 150014) :
    execute code 1 s=some {s with pc:=back+2} ∧ Halted code {s with pc:=back+2} := by
  refine ⟨?_,at₇⟩
  simp [execute,step,pc,at₀,not_lt.mpr fin]

theorem skip (s : MachineState) (pc : s.pc=0) (lt : s.indices 150014<s.indices 150010)
    (miss : s.registers 201<s.memory (addr s)) :
    execute code 6 s=some (reject (probe s)) := by
  simp [execute,step,pc,at₀,at₁,at₂,at₃,at₄,at₆,lt,addr] at miss ⊢
  simp [miss,at₆,reject,probe,addr]

theorem keep (s o : MachineState) (pc : s.pc=0) (lt : s.indices 150014<s.indices 150010)
    (yes : s.memory (addr s)≤s.registers 201) (t : ℕ)
    (ex : execute gatherProgram t (probe s)=some o) (hh : Halted gatherProgram o) :
    execute code (t+8) s=some (accept o) := by
  have enter : execute code 5 s=some (relocateState gate.length (probe s)) := by
    simp [execute,step,pc,at₀,at₁,at₂,at₃,at₄,lt,addr] at yes ⊢
    simp [not_lt.mpr yes,probe,addr,relocateState,gate]
  have embedded:=embedProgram_execute gate gatherProgram tail (.copy 0 0 back) t (probe s) o ex
  have hit:=embedProgram_halt_target gate gatherProgram tail (.copy 0 0 back) o hh
  change code[gate.length+o.pc]?=some _ at hit
  have jump : execute code 1 (relocateState gate.length o)=some {o with pc:=back} := by
    simp [execute,step,hit,relocateState]
  have bumps : execute code 2 {o with pc:=back}=some (accept o) := by simp [execute,step,at₅,at₆,accept]
  have a:=NLAScalarTrialSelector.execute_trans code 5 t s _ _ enter embedded
  have b:=NLAScalarTrialSelector.execute_trans code (5+t) 1 s _ _ a jump
  have c:=NLAScalarTrialSelector.execute_trans code (5+t+1) 2 s _ _ b bumps
  convert c using 2 <;> omega
end NLARootAssemblyRetainedScan
end
