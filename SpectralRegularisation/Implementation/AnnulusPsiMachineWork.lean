module

/- Compute the annulus factor from the ordinary integer degree by seven fixed
   instructions. The single conversion is the model's allowed indexToReal. -/
public import SpectralRegularisation.Implementation.AnnulusNumericsWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAAnnulusPsiMachine
open DeterministicSpectralRegularisation NLAAnnulusNumerics

def psiProgram : Program := [
  .indexToReal 5 0 1,
  .literal 7 1048576 2,
  .mul 5 7 5 3,
  .literal 8 1 4,
  .div 5 8 5 5,
  .add 5 8 5 6,
  .halt]

def psiState (s : MachineState) : MachineState :=
  {s with
    pc := 6
    registers := Function.update (Function.update (Function.update s.registers 7 1048576) 8 1)
      5 (1+(1048576*(s.indices 0:ℝ))⁻¹)}

theorem psiProgram_length : psiProgram.length=7 := by decide

theorem psiProgram_execute (m : ℕ) (hm : 0<m) (s : MachineState)
    (hpc : s.pc=0) (hCount : s.indices 0=m) :
    execute psiProgram 6 s=some (psiState s) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hd : (1048576:ℝ)*(m:ℝ)≠0 := by positivity
  simp [execute,step,psiProgram,psiState,hpc,hCount,hd,div_eq_mul_inv]
  funext r
  by_cases h5 : r=5 <;> by_cases h7 : r=7 <;> by_cases h8 : r=8 <;>
    simp_all [Function.update_apply]

theorem psiState_value (m : ℕ) (s : MachineState) (hCount : s.indices 0=m) :
    (psiState s).registers 5=psi m := by
  norm_num [psiState,psi,hCount]

theorem psiState_frames (s : MachineState) :
    (psiState s).memory=s.memory ∧ (psiState s).indices=s.indices ∧
    (∀ r, r≠5 → r≠7 → r≠8 → (psiState s).registers r=s.registers r) := by
  refine ⟨rfl,rfl,?_⟩
  intro r h5 h7 h8
  simp [psiState,Function.update_of_ne h5,Function.update_of_ne h7,Function.update_of_ne h8]

theorem psiProgram_correct (m : ℕ) (hm : 0<m) (s : MachineState)
    (hpc : s.pc=0) (hCount : s.indices 0=m) :
    ∃ final, execute psiProgram 6 s=some final ∧ Halted psiProgram final ∧ final.pc=6 ∧
      final.registers 5=psi m ∧ final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ r, r≠5 → r≠7 → r≠8 → final.registers r=s.registers r) := by
  exact ⟨psiState s,psiProgram_execute m hm s hpc hCount,
    by simp [Halted,psiProgram,psiState],rfl,psiState_value m s hCount,
    (psiState_frames s).1,(psiState_frames s).2.1,(psiState_frames s).2.2⟩

theorem psiProgram_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (hm : 0<m) (s : MachineState) (hpc : s.pc=before.length) (hCount : s.indices 0=m) :
    ∃ final, execute (embedProgram before psiProgram after stop) 6 s=some final ∧
      (embedProgram before psiProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+6 ∧ final.registers 5=psi m ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ r, r≠5 → r≠7 → r≠8 → final.registers r=s.registers r) := by
  obtain ⟨final,he,hh,hp,hv,hmemory,hi,hr⟩ := psiProgram_correct m hm {s with pc:=0} rfl hCount
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hRun := embedProgram_execute before psiProgram after stop 6 {s with pc:=0} final he
  rw [hStart] at hRun
  exact ⟨relocateState before.length final,hRun,embedProgram_halt_target before psiProgram after stop final hh,
    congrArg (before.length+·) hp,hv,hmemory,hi,hr⟩

end NLAAnnulusPsiMachine
end
