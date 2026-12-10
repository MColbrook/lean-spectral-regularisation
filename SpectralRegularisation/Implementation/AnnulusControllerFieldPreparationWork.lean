module

public import SpectralRegularisation

@[expose] public section

/-! Small charged field preparations. Precision250/251 are copied before the
first query may clobber them. Their numerical interpretation is inherited from
the already executed precision theorem, never recomputed or asserted here. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusControllerFieldPreparation
open DeterministicSpectralRegularisation

def precisionCacheProgram : Program := [.copy 6000 250 1,.copy 6001 251 2,.halt]

def precisionCacheState (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 6000
    (s.registers 250)) 6001 (s.registers 251)}

theorem precisionCacheProgram_length : precisionCacheProgram.length=3 := by decide

theorem precisionCache_execute (s : MachineState) (hpc : s.pc=0) :
    execute precisionCacheProgram 2 s=some (precisionCacheState s) := by
  simp [execute,step,precisionCacheProgram,precisionCacheState,hpc]

theorem precisionCache_correct (eta a : ℝ) (s : MachineState) (hpc : s.pc=0)
    (hEta : s.registers 250=eta) (hA : s.registers 251=a) :
    ∃ final,execute precisionCacheProgram 2 s=some final ∧
      Halted precisionCacheProgram final ∧ final.pc=2 ∧
      final.registers 6000=eta ∧ final.registers 6001=a ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠6000 → i≠6001 → final.registers i=s.registers i) := by
  refine ⟨precisionCacheState s,precisionCache_execute s hpc,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [Halted,precisionCacheProgram,precisionCacheState]
  · simp [precisionCacheState,hEta]
  · simp [precisionCacheState,hA]
  · intro i h0 h1
    simp [precisionCacheState,Function.update_of_ne h0,Function.update_of_ne h1]

theorem precisionCache_in_caller (before after : Program) (stop : Instruction)
    (eta a : ℝ) (s : MachineState) (hpc : s.pc=before.length)
    (hEta : s.registers 250=eta) (hA : s.registers 251=a) :
    ∃ final,execute (embedProgram before precisionCacheProgram after stop) 2 s=some final ∧
      (embedProgram before precisionCacheProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+2 ∧ final.registers 6000=eta ∧ final.registers 6001=a ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠6000 → i≠6001 → final.registers i=s.registers i) := by
  obtain ⟨t,he,hh,hp,hRest⟩:=precisionCache_correct eta a {s with pc:=0} rfl hEta hA
  have hs : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have h:=embedProgram_execute before precisionCacheProgram after stop 2 {s with pc:=0} t he
  rw [hs] at h
  exact ⟨relocateState before.length t,h,embedProgram_halt_target before _ after stop t hh,
    congrArg (before.length+·) hp,hRest⟩

def filterArgsProgram : Program := [
  .copy 8 10 1,.copy 9 11 2,.indexToReal 0 30000 3,.literal 1 3 4,
  .add 0 0 1 5,.mul 10 0 12 6,.add 10 10 6001 7,.halt]

def filterArgsState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 8 (s.registers 10)
  let r:=Function.update r 9 (s.registers 11)
  let r:=Function.update r 0 (s.indices 30000:ℝ)
  let r:=Function.update r 1 3
  let r:=Function.update r 0 ((s.indices 30000:ℝ)+3)
  let r:=Function.update r 10 (((s.indices 30000:ℝ)+3)*s.registers 12)
  {s with pc:=7,registers:=Function.update r 10 (((s.indices 30000:ℝ)+3)*s.registers 12+s.registers 6001)}

theorem filterArgsProgram_length : filterArgsProgram.length=8 := by decide

theorem filterArgs_execute (s : MachineState) (hpc : s.pc=0) :
    execute filterArgsProgram 7 s=some (filterArgsState s) := by
  simp [execute,step,filterArgsProgram,filterArgsState,hpc]

theorem filterArgs_correct (m : ℕ) (Y : ℂ) (R a : ℝ) (s : MachineState)
    (hpc : s.pc=0) (hM : s.indices 30000=m)
    (hY : (⟨s.registers 10,s.registers 11⟩ : ℂ)=Y)
    (hR : s.registers 12=R) (hA : s.registers 6001=a) :
    ∃ final,execute filterArgsProgram 7 s=some final ∧ Halted filterArgsProgram final ∧
      final.pc=7 ∧ (⟨final.registers 8,final.registers 9⟩ : ℂ)=Y ∧
      final.registers 10=((m+3:ℕ):ℝ)*R+a ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠0 → i≠1 → i≠8 → i≠9 → i≠10 → final.registers i=s.registers i) := by
  refine ⟨filterArgsState s,filterArgs_execute s hpc,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [Halted,filterArgsProgram,filterArgsState]
  · simpa [filterArgsState] using hY
  · simp [filterArgsState,hM,hR,hA,Nat.cast_add]
  · intro i h0 h1 h8 h9 h10
    simp [filterArgsState,Function.update_of_ne h0,Function.update_of_ne h1,
      Function.update_of_ne h8,Function.update_of_ne h9,Function.update_of_ne h10]

theorem filterArgs_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (Y : ℂ) (R a : ℝ) (s : MachineState)
    (hpc : s.pc=before.length) (hM : s.indices 30000=m)
    (hY : (⟨s.registers 10,s.registers 11⟩ : ℂ)=Y)
    (hR : s.registers 12=R) (hA : s.registers 6001=a) :
    ∃ final,execute (embedProgram before filterArgsProgram after stop) 7 s=some final ∧
      (embedProgram before filterArgsProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+7 ∧ (⟨final.registers 8,final.registers 9⟩ : ℂ)=Y ∧
      final.registers 10=((m+3:ℕ):ℝ)*R+a ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠0 → i≠1 → i≠8 → i≠9 → i≠10 → final.registers i=s.registers i) := by
  obtain ⟨t,he,hh,hp,hRest⟩:=filterArgs_correct m Y R a {s with pc:=0} rfl hM hY hR hA
  have hs : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have h:=embedProgram_execute before filterArgsProgram after stop 7 {s with pc:=0} t he
  rw [hs] at h
  exact ⟨relocateState before.length t,h,embedProgram_halt_target before _ after stop t hh,
    congrArg (before.length+·) hp,hRest⟩

end NLAAnnulusControllerFieldPreparation
end
