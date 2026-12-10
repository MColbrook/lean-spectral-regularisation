module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellMachineWork

@[expose] public section

/-! The actual cell branch graph executes in at most nine ticks after
the sixteen-tick setup. Runtime depends on comparisons only, never on the
magnitudes or encoding lengths of any coordinate, score or label. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCellRuntime
open DeterministicSpectralRegularisation NLAFastL1TopTwoCellMachine

def bodyOutput (s : MachineState) : MachineState :=
  if s.registers 8<s.registers 0 then
    if s.registers 6<s.registers 1 then promoteState s
    else if s.registers 7=s.registers 2 then {s with pc:=34}
    else if s.registers 8<s.registers 3 then
      if s.registers 6<s.registers 4 then secondState s else {s with pc:=34}
    else secondState s
  else emptyState s

theorem body_execute (s : MachineState) (hp : s.pc=16) :
    ∃ ticks,execute updateProgram ticks s=some (bodyOutput s) ∧ ticks ≤ 9 := by
  by_cases h0 : s.registers 8<s.registers 0
  · have he0:=first_present_execute s hp h0
    by_cases h1 : s.registers 6<s.registers 1
    · refine ⟨7,?_,by decide⟩
      rw [show (7:ℕ)=1+6 by decide,execute_add,he0,Option.bind_some]
      simpa [bodyOutput,h0,h1,promoteState] using promote_execute {s with pc:=21} rfl h1
    · have he1:=first_retained_execute {s with pc:=21} rfl h1
      by_cases h2 : s.registers 7=s.registers 2
      · refine ⟨4,?_,by decide⟩
        rw [show (4:ℕ)=1+(1+2) by decide,execute_add,he0,Option.bind_some,
          execute_add,he1,Option.bind_some]
        simpa [bodyOutput,h0,h1,h2] using same_label_execute {s with pc:=27} rfl h2
      · obtain ⟨t,he2,ht⟩:=different_label_execute {s with pc:=27} rfl h2
        by_cases h3 : s.registers 8<s.registers 3
        · by_cases h4 : s.registers 6<s.registers 4
          · refine ⟨1+1+t+5,?_,by omega⟩
            rw [show 1+1+t+5=1+(1+(t+5)) by omega,execute_add,he0,Option.bind_some,
              execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some]
            simpa [bodyOutput,h0,h1,h2,h3,h4,secondState] using
              second_replace_execute {s with pc:=29} rfl h3 h4
          · refine ⟨1+1+t+2,?_,by omega⟩
            rw [show 1+1+t+2=1+(1+(t+2)) by omega,execute_add,he0,Option.bind_some,
              execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some]
            simpa [bodyOutput,h0,h1,h2,h3,h4] using
              second_retain_execute {s with pc:=29} rfl h3 h4
        · refine ⟨1+1+t+4,?_,by omega⟩
          rw [show 1+1+t+4=1+(1+(t+4)) by omega,execute_add,he0,Option.bind_some,
            execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some]
          simpa [bodyOutput,h0,h1,h2,h3,secondState] using
            second_empty_execute {s with pc:=29} rfl h3
  · exact ⟨5,by simpa only [bodyOutput,if_neg h0] using first_empty_execute s hp h0,by decide⟩

theorem body_frames (s : MachineState) : (bodyOutput s).pc=34 ∧
    (bodyOutput s).indices=s.indices ∧ (bodyOutput s).registers=s.registers := by
  unfold bodyOutput
  split_ifs <;> exact ⟨rfl,rfl,rfl⟩

theorem update_execute (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,execute updateProgram ticks s=some (bodyOutput (readyState s)) ∧
      Halted updateProgram (bodyOutput (readyState s)) ∧ ticks ≤ 25 := by
  obtain ⟨t,he,ht⟩:=body_execute (readyState s) rfl
  refine ⟨16+t,?_,halted _ (body_frames _).1,by omega⟩
  rw [execute_add,setup_execute s hp,Option.bind_some]
  exact he

end NLAFastL1TopTwoCellRuntime
end
