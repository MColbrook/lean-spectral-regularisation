module

public import SpectralRegularisation.Implementation.RootFFTIndexPhasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTIndexPrimitives
open DeterministicSpectralRegularisation

theorem half_loop_execute (remaining : ℕ) :
    ∀(bit q : ℕ) (s : MachineState),bit < 2 → s.pc=5 →
      s.indices 62201=q → s.indices 62202=2*remaining+bit →
      s.indices 62203=2 → s.indices 62204=1 →
      ∃final,execute halvingProgram (3*remaining+1) s=some final ∧
        final.pc=8 ∧ final.indices 62201=q+remaining ∧ final.indices 62202=bit ∧
        final.memory=s.memory ∧ final.registers=s.registers ∧
        (∀i,i < 62201 ∨ 62206 ≤ i → final.indices i=s.indices i) := by
  induction remaining with
  | zero =>
    intro bit q s hb hp hq hr h2 h1
    refine ⟨{s with pc:=8},?_,rfl,?_,?_,rfl,rfl,?_⟩
    · simpa using half_finish_execute s hp (by rw [hr,h2]; simpa using hb)
    · simpa using hq
    · simpa using hr
    · intro i hi
      rfl
  | succ remaining ih =>
    intro bit q s hb hp hq hr h2 h1
    have he:=half_body_execute s hp (by rw [hr,h2]; omega)
    have hq' : (halfBody s).indices 62201=q+1 := by simp [halfBody,hq,h1]
    have hr' : (halfBody s).indices 62202=2*remaining+bit := by
      change s.indices 62202-s.indices 62203=2*remaining+bit
      omega
    obtain ⟨final,hf,hpc,hfq,hfr,hm,hreg,hidx⟩:=ih bit (q+1) (halfBody s) hb rfl
      hq' hr' (by simp [halfBody,h2]) (by simp [halfBody,h1])
    refine ⟨final,?_,hpc,?_,hfr,hm,hreg,?_⟩
    · rw [show 3*(remaining+1)+1=3+(3*remaining+1) by omega,
        execute_add,he,Option.bind_some]
      exact hf
    · omega
    · intro i hi
      rw [hidx i hi]
      simp [halfBody,
        Function.update_of_ne (by omega : i≠62201),
        Function.update_of_ne (by omega : i≠62202)]

theorem halvingProgram_correct (s : MachineState) (hp : s.pc=0) :
    ∃final,execute halvingProgram (3*(s.indices 62200/2)+6) s=some final ∧
      Halted halvingProgram final ∧ final.pc=8 ∧
      final.indices 62201=s.indices 62200/2 ∧
      final.indices 62202=s.indices 62200%2 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀i,i < 62201 ∨ 62206 ≤ i → final.indices i=s.indices i) := by
  obtain ⟨final,he,hpc,hq,hr,hm,hreg,hidx⟩:=half_loop_execute (s.indices 62200/2)
    (s.indices 62200%2) 0 (halfInitialized s) (by omega) rfl
    (by simp [halfInitialized]) (by simp [halfInitialized]; omega)
    (by simp [halfInitialized]) (by simp [halfInitialized])
  refine ⟨final,?_,?_,hpc,by simpa using hq,hr,hm,hreg,?_⟩
  · rw [show 3*(s.indices 62200/2)+6=5+(3*(s.indices 62200/2)+1) by omega,
      execute_add,half_initialize_execute s hp,Option.bind_some]
    exact he
  · change halvingProgram[final.pc]?=some .halt
    rw [hpc]
    rfl
  · intro i hi
    rw [hidx i hi]
    simp [halfInitialized,
      Function.update_of_ne (by omega : i≠62201),
      Function.update_of_ne (by omega : i≠62202),
      Function.update_of_ne (by omega : i≠62203),
      Function.update_of_ne (by omega : i≠62204),
      Function.update_of_ne (by omega : i≠62205)]

theorem halvingProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) :
    ∃final,execute (embedProgram before halvingProgram after stop)
        (3*(s.indices 62200/2)+6) s=some final ∧
      (embedProgram before halvingProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+8 ∧ final.indices 62201=s.indices 62200/2 ∧
      final.indices 62202=s.indices 62200%2 ∧ final.memory=s.memory ∧
      final.registers=s.registers ∧
      (∀i,i < 62201 ∨ 62206 ≤ i → final.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨final,he,hh,hpc,hq,hr,hm,hreg,hidx⟩:=halvingProgram_correct initial rfl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before halvingProgram after stop
    (3*(s.indices 62200/2)+6) initial final he
  rw [hs] at ht
  exact ⟨relocateState before.length final,ht,
    embedProgram_halt_target before halvingProgram after stop final hh,
    congrArg (before.length+·) hpc,hq,hr,hm,hreg,hidx⟩

theorem halvingProgram_clock_bound (n : ℕ) :
    3*(n/2)+6 ≤ 2*n+6 := by omega

end NLARootFFTIndexPrimitives
end
