module

public import SpectralRegularisation.Implementation.RootTerminalEnergyWindowWork

@[expose] public section

/-! Load the squared row/column norm from the actual score producer's
interleaved arrays, apply the clocked norm program, and store the result
in a persistent real register. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNorm
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def energyPtr (row : Bool) : ℕ := if row then 120011 else 120010
def estimateReg (row : Bool) : ℕ := if row then 129031 else 129032

def loadEnergy (row : Bool) : Program := [
  .indexAdd 129010 4 4 1,.indexAdd 129010 129010 (energyPtr row) 2,.read 0 129010 3,.halt]
def saveEstimate (row : Bool) : Program := [.copy (estimateReg row) 1 1,.halt]
def oneProgram (row : Bool) := sequenceProgram (loadEnergy row) (sequenceProgram program (saveEstimate row))

def energy (row : Bool) (s : MachineState) : ℝ := s.memory (s.indices (energyPtr row)+2*s.indices 4)

def loaded (row : Bool) (s : MachineState) : MachineState :=
  { s with
    pc:=3
    indices:=Function.update s.indices 129010 (s.indices (energyPtr row)+2*s.indices 4)
    registers:=Function.update s.registers 0 (energy row s) }

def saved (row : Bool) (v : MachineState) : MachineState :=
  {v with pc:=1,registers:=Function.update v.registers (estimateReg row) (v.registers 1)}

theorem load_correct (row : Bool) (s : MachineState) (pc : s.pc=0) :
    execute (loadEnergy row) 3 s=some (loaded row s) ∧ Halted (loadEnergy row) (loaded row s) := by
  cases row <;> refine ⟨?_,rfl⟩ <;>
    simp [loaded,energy,loadEnergy,energyPtr,execute,step,pc,two_mul,Nat.add_comm,Function.update_idem]

theorem one_correct (row : Bool) (b : ℕ) (s : MachineState) (pc : s.pc=0)
    (hp : 0<energy row s) (hi : energy row s≤(4:ℝ)^b) (lo : 1≤(4:ℝ)^b*energy row s) :
    ∃ t f,execute (oneProgram row) t s=some f ∧ Halted (oneProgram row) f ∧ t≤8*b+30 ∧
      Real.sqrt (energy row s)≤f.registers (estimateReg row) ∧
      f.registers (estimateReg row)≤(101/100)*Real.sqrt (energy row s) ∧
      f.memory=s.memory ∧ (∀ k,k≠129010 → f.indices k=s.indices k) ∧
      ∀ k,8≤k → k≠estimateReg row → f.registers k=s.registers k := by
  have init:=load_correct row s pc
  let s1:={loaded row s with pc:=0}
  have e0 : s1.registers 0=energy row s:=by simp [s1,loaded]
  obtain ⟨t,v,run,halt,cost,lower,upper,_,memory,indices,regs⟩:=
    program_correct b s1 rfl (e0 ▸ hp) (e0 ▸ hi) (e0 ▸ lo)
  let u:={v with pc:=0}
  have es : execute (saveEstimate row) 1 u=some (saved row u) := by
    simp [saveEstimate,saved,execute,step,u]
  have hs : Halted (saveEstimate row) (saved row u):=rfl
  have run2:=execute_sequence _ _ _ _ _ _ _ run halt es
  have halt2:=halted_sequence program (saveEstimate row) _ hs
  refine ⟨3+1+(t+1+1),_,execute_sequence _ _ _ _ _ _ _ init.1 init.2 run2,
    halted_sequence _ _ _ halt2,by omega,?_,?_,memory,?_,?_⟩
  · change Real.sqrt (energy row s)≤(saved row u).registers (estimateReg row)
    simpa [saved,u,e0] using lower
  · change (saved row u).registers (estimateReg row)≤(101/100)*Real.sqrt (energy row s)
    simpa [saved,u,e0] using upper
  · intro k hk
    change v.indices k=s.indices k
    rw [indices]
    exact Function.update_of_ne hk _ _
  · intro k hk havoid
    change (saved row u).registers k=s.registers k
    have e :=regs k hk
    simpa [saved,u,s1,loaded,Function.update_of_ne havoid,Function.update_of_ne (by omega : k≠0)] using e

end NLARootTerminalNorm
end
