module

public import SpectralRegularisation.Implementation.RootFFTIndexPhasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTIndexPrimitives
open DeterministicSpectralRegularisation

theorem power_loop_execute (remaining : ℕ) :
    ∀s : MachineState,s.pc=4 →
      s.indices 62302+remaining=s.indices 62300 →
      s.indices 62303=2 → s.indices 62304=1 →
      ∃final,execute powerProgram (3*remaining+1) s=some final ∧
        final.pc=7 ∧ final.indices 62301=s.indices 62301*2^remaining ∧
        final.indices 62302=s.indices 62300 ∧
        final.memory=s.memory ∧ final.registers=s.registers ∧
        (∀i,i < 62301 ∨ 62305 ≤ i → final.indices i=s.indices i) := by
  induction remaining with
  | zero =>
    intro s hp hc h2 h1
    refine ⟨{s with pc:=7},?_,rfl,?_,?_,rfl,rfl,?_⟩
    · simpa using power_finish_execute s hp (by omega)
    · simp
    · simpa using hc
    · intro i hi
      rfl
  | succ remaining ih =>
    intro s hp hc h2 h1
    have he:=power_body_execute s hp (by omega)
    have hc' : (powerBody s).indices 62302+remaining=(powerBody s).indices 62300 := by
      change s.indices 62302+s.indices 62304+remaining=s.indices 62300
      omega
    obtain ⟨final,hf,hpc,hval,hcounter,hm,hreg,hidx⟩:=ih (powerBody s) rfl hc'
      (by simp [powerBody,h2]) (by simp [powerBody,h1])
    refine ⟨final,?_,hpc,?_,?_,hm,hreg,?_⟩
    · rw [show 3*(remaining+1)+1=3+(3*remaining+1) by omega,
        execute_add,he,Option.bind_some]
      exact hf
    · simpa [powerBody,h2,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hval
    · simpa [powerBody] using hcounter
    · intro i hi
      rw [hidx i hi]
      simp [powerBody,
        Function.update_of_ne (by omega : i≠62301),
        Function.update_of_ne (by omega : i≠62302)]

theorem powerProgram_correct (s : MachineState) (hp : s.pc=0) :
    ∃final,execute powerProgram (3*s.indices 62300+5) s=some final ∧
      Halted powerProgram final ∧ final.pc=7 ∧
      final.indices 62301=2^s.indices 62300 ∧ final.indices 62302=s.indices 62300 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀i,i < 62301 ∨ 62305 ≤ i → final.indices i=s.indices i) := by
  obtain ⟨final,he,hpc,hval,hcounter,hm,hreg,hidx⟩:=power_loop_execute (s.indices 62300)
    (powerInitialized s) rfl (by simp [powerInitialized])
    (by simp [powerInitialized]) (by simp [powerInitialized])
  refine ⟨final,?_,?_,hpc,?_,?_,hm,hreg,?_⟩
  · rw [show 3*s.indices 62300+5=4+(3*s.indices 62300+1) by omega,
      execute_add,power_initialize_execute s hp,Option.bind_some]
    exact he
  · change powerProgram[final.pc]?=some .halt
    rw [hpc]
    rfl
  · simpa [powerInitialized] using hval
  · simpa [powerInitialized] using hcounter
  · intro i hi
    rw [hidx i hi]
    simp [powerInitialized,
      Function.update_of_ne (by omega : i≠62301),
      Function.update_of_ne (by omega : i≠62302),
      Function.update_of_ne (by omega : i≠62303),
      Function.update_of_ne (by omega : i≠62304)]

theorem powerProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) :
    ∃final,execute (embedProgram before powerProgram after stop)
        (3*s.indices 62300+5) s=some final ∧
      (embedProgram before powerProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+7 ∧ final.indices 62301=2^s.indices 62300 ∧
      final.indices 62302=s.indices 62300 ∧ final.memory=s.memory ∧
      final.registers=s.registers ∧
      (∀i,i < 62301 ∨ 62305 ≤ i → final.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨final,he,hh,hpc,hval,hcounter,hm,hreg,hidx⟩:=powerProgram_correct initial rfl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before powerProgram after stop
    (3*s.indices 62300+5) initial final he
  rw [hs] at ht
  exact ⟨relocateState before.length final,ht,
    embedProgram_halt_target before powerProgram after stop final hh,
    congrArg (before.length+·) hpc,hval,hcounter,hm,hreg,hidx⟩

end NLARootFFTIndexPrimitives
end
