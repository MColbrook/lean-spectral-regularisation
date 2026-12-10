module

public import SpectralRegularisation.Implementation.RootQuotientFFTFusedPhasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation

theorem body_execute (s : MachineState) (hp : s.pc=4)
    (hlt : s.indices 62006 < s.indices 62000) :
    execute program (29+(if s.indices 62006 < s.indices 62001 then 3 else 0)) s=
      some (bodyResult s) := by
  have hfirst : execute program 1 s=some {s with pc:=5} := by
    simp [execute,step,program,hp,hlt]
  by_cases h : s.indices 62006 < s.indices 62001
  · have hselect : execute program 4 {s with pc:=5}=some (selected s) := by
      simpa [h,selected] using (select_execute {s with pc:=5} rfl)
    have hsign : execute program 3 (loaded (addressed (selected s)))=
        some (signed (loaded (addressed (selected s)))) := by
      simpa [loaded,addressed,selected,h] using
        (sign_execute (loaded (addressed (selected s))) rfl)
    simp only [if_pos h,bodyResult]
    rw [show 29+3=1+(4+(6+(6+(3+(4+(6+2)))))) by decide,
      execute_add,hfirst,Option.bind_some,
      execute_add,hselect,Option.bind_some,
      execute_add,address_execute _ rfl,Option.bind_some,
      execute_add,load_execute _ rfl,Option.bind_some,
      execute_add,hsign,Option.bind_some,
      execute_add,arithmetic_execute _ rfl,Option.bind_some,
      execute_add,store_execute _ rfl,Option.bind_some]
    exact advance_execute _ rfl
  · have hselect : execute program 3 {s with pc:=5}=some (selected s) := by
      simpa [h,selected] using (select_execute {s with pc:=5} rfl)
    have hsign : execute program 1 (loaded (addressed (selected s)))=
        some (signed (loaded (addressed (selected s)))) := by
      simpa [loaded,addressed,selected,h] using
        (sign_execute (loaded (addressed (selected s))) rfl)
    simp only [if_neg h,bodyResult]
    rw [show 29+0=1+(3+(6+(6+(1+(4+(6+2)))))) by decide,
      execute_add,hfirst,Option.bind_some,
      execute_add,hselect,Option.bind_some,
      execute_add,address_execute _ rfl,Option.bind_some,
      execute_add,load_execute _ rfl,Option.bind_some,
      execute_add,hsign,Option.bind_some,
      execute_add,arithmetic_execute _ rfl,Option.bind_some,
      execute_add,store_execute _ rfl,Option.bind_some]
    exact advance_execute _ rfl

theorem finish_execute (s : MachineState) (hp : s.pc=4)
    (hge : s.indices 62000 ≤ s.indices 62006) :
    execute program 1 s=some {s with pc:=38} := by
  simp [execute,step,program,hp,Nat.not_lt.mpr hge]

theorem halt_state (s : MachineState) :
    Halted program {s with pc:=38} := by
  exact program_halt

end NLARootQuotientFFTFusedButterfly
end
