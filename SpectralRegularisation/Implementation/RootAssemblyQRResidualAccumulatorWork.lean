module

public import SpectralRegularisation.Implementation.RootAssemblyQRResidualAccumulatorStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

theorem remaining_energy (k:ℕ) (a:MachineState) (control:a.pc=6) (one:a.indices 99=1)
    (endAt:a.indices 97+k=a.indices 98):
    ∃ f:MachineState,execute packedEnergyProgram (5*k+1) a=some f ∧ Halted packedEnergyProgram f ∧
      f.registers 10=a.registers 10+wordEnergy a.memory (a.indices 97) k ∧ f.memory=a.memory ∧
      (∀ (i : ℕ), 103 ≤ i → f.indices i=a.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=a.registers i):=by
  induction k generalizing a with
  | zero =>
    obtain ⟨ex,stop⟩:=stop_energy a control (by simpa using endAt)
    exact ⟨_,by simpa using ex,stop,by simp [wordEnergy],rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  | succ k ih =>
    have go:=one_energy_word a control one (by omega)
    let g:=energyNext a
    have gp:g.indices 97=a.indices 97+1:=by simp [g,energyNext]
    have gi:g.indices 98=a.indices 98:=by simp [g,energyNext]
    obtain ⟨f,rest,stop,total,mem,idx,reg⟩:=ih g rfl (by simpa [g,energyNext] using one)
      (by rw [gp,gi];omega)
    refine ⟨f,?_,stop,?_,mem,?_,?_⟩
    · rw [show 5*(k+1)+1=5+(5*k+1) by omega,execute_add,go]
      exact rest
    · rw [total,gp]
      change a.registers 10+a.memory (a.indices 97)*a.memory (a.indices 97)+wordEnergy a.memory (a.indices 97+1) k=_
      rw [wordEnergy,pow_two,add_assoc]
    · intro i hi
      exact (idx i hi).trans (by simp [g,energyNext,Function.update_of_ne (by omega:i≠97)])
    · intro i hi
      exact (reg i hi).trans (by simp [g,energyNext,Function.update_of_ne (by omega:i≠10),Function.update_of_ne (by omega:i≠11)])

/-- Ten instructions per complex entry and seven setup/exit instructions.
All memory cells remain unchanged. -/
theorem packed_energy (s:MachineState) (pc:s.pc=0):
    ∃ f:MachineState,execute packedEnergyProgram (10*s.indices 106+7) s=some f ∧ Halted packedEnergyProgram f ∧
      f.registers 10=wordEnergy s.memory (s.indices 105) (2*s.indices 106) ∧ f.memory=s.memory ∧
      (∀ (i : ℕ), 103 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  let a:=energyStart s
  have run:=initialize_energy s pc
  obtain ⟨f,remaining,stop,value,mem,idx,reg⟩:=remaining_energy (2*s.indices 106) a rfl
    (by simp [a,energyStart]) (by simp [a,energyStart];omega)
  refine ⟨f,?_,stop,?_,mem,?_,?_⟩
  · rw [show 10*s.indices 106+7=6+(5*(2*s.indices 106)+1) by omega,execute_add,run]
    exact remaining
  · simpa [a,energyStart] using value
  · intro i hi
    exact (idx i hi).trans (by simp [a,energyStart,Function.update_of_ne (by omega:i≠97),Function.update_of_ne (by omega:i≠98),Function.update_of_ne (by omega:i≠99)])
  · intro i hi
    exact (reg i hi).trans (by simp [a,energyStart,Function.update_of_ne (by omega:i≠10)])
end NLARootMixedQR
end
