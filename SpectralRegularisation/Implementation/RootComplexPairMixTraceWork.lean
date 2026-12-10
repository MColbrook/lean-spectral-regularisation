module

public import SpectralRegularisation.Implementation.RootComplexPairMixFieldWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

def calculatedMix (s : MachineState) : MachineState :=
  field5 (field4 (field3 (field2 (field1 (field0 s)))))

theorem initialise_execute (s : MachineState) (hpc : s.pc=0) :
    execute mixProgram 2 s=some (initialisedMix s) := by
  simp [execute,step,mixProgram,initialisedMix,hpc]

theorem prepare_execute (s : MachineState) (hpc : s.pc=2)
    (hlt : s.indices 48500 < s.indices 0) (hone : s.indices 48504=1) :
    execute mixProgram 10 s=some (preparedMix s) := by
  simp [execute,step,mixProgram,preparedMix,hpc,hlt,hone]

theorem execute_join {p : Program} {s t u : MachineState} {a b : ℕ}
    (h : execute p a s=some t) (g : execute p b t=some u) :
    execute p (a+b) s=some u := by
  rw [execute_add,h]
  exact g

theorem fields_execute (s : MachineState) (hpc : s.pc=12) :
    execute mixProgram 28 s=some (calculatedMix s) := by
  have h0:=field0_execute s hpc
  have h1:=field1_execute (field0 s) rfl
  have h2:=field2_execute (field1 (field0 s)) rfl
  have h3:=field3_execute (field2 (field1 (field0 s))) rfl
  have h4:=field4_execute (field3 (field2 (field1 (field0 s)))) rfl
  have h5:=field5_execute (field4 (field3 (field2 (field1 (field0 s))))) rfl
  have h45:=execute_join h4 h5
  have h345:=execute_join h3 h45
  have h2345:=execute_join h2 h345
  have h12345:=execute_join h1 h2345
  exact execute_join h0 h12345


theorem calculatedMix_values (s : MachineState) :
    (calculatedMix s).registers 4=
      (mixFirst s.registers ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩).re ∧
    (calculatedMix s).registers 5=
      (mixFirst s.registers ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩).im ∧
    (calculatedMix s).registers 6=
      (mixSecond s.registers ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩).re ∧
    (calculatedMix s).registers 7=
      (mixSecond s.registers ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩).im := by
  simp [calculatedMix,field5,field4,field3,field2,field1,field0,mixFirst,mixSecond,
    Complex.mul_re,Complex.mul_im]

theorem calculatedMix_frame (s : MachineState) :
    (calculatedMix s).memory=s.memory ∧ (calculatedMix s).indices=s.indices ∧
    (∀r, 10 ≤ r → (calculatedMix s).registers r=s.registers r) := by
  refine ⟨rfl,rfl,?_⟩
  intro r hr
  simp [calculatedMix,field5,field4,field3,field2,field1,field0,Function.update_apply,show r ≠ 8 by omega,show r ≠ 9 by omega,show r ≠ 4 by omega,
    show r ≠ 5 by omega,show r ≠ 6 by omega,show r ≠ 7 by omega]

theorem write_execute (s : MachineState) (hpc : s.pc=40)
    (hone : s.indices 48504=1) :
    execute mixProgram 6 s=some (writtenMix s) := by
  simp [execute,step,mixProgram,writtenMix,writeFour,hpc,hone]

theorem advance_execute (s : MachineState) (hpc : s.pc=46)
    (hone : s.indices 48504=1) :
    execute mixProgram 1 s=some (advancedMix s) := by
  simp [execute,step,mixProgram,advancedMix,hpc,hone]

theorem finish_execute (s : MachineState) (hpc : s.pc=2)
    (hge : s.indices 0 ≤ s.indices 48500) :
    execute mixProgram 1 s=some {s with pc:=47} ∧ Halted mixProgram {s with pc:=47} := by
  simp [execute,step,mixProgram,hpc,Nat.not_lt.mpr hge,Halted]

end NLARootComplexPairMix
end
