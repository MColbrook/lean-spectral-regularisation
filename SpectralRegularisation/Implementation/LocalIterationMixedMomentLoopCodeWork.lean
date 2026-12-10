module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork

@[expose] public section

/-! Attributed ordinary counted-loop embedding. It charges a real guard
and a real index increment; each caller constructs its body execution.
The kernel remains abstract so closed imported code is not expanded. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentLoopCode
open DeterministicSpectralRegularisation

def header (counter limit : ℕ) (kernel : Program) : Program :=
  [.indexBranchLT counter limit 1 (kernel.length+1)]

def code (counter limit one : ℕ) (kernel : Program) : Program :=
  embedProgram (header counter limit kernel) kernel [.halt] (.indexAdd counter counter one 0)

theorem header_length (counter limit : ℕ) (kernel : Program) :
    (header counter limit kernel).length=1 := rfl

theorem guard_at (counter limit one : ℕ) (kernel : Program) :
    (code counter limit one kernel)[0]?=
      some (.indexBranchLT counter limit 1 (kernel.length+1)) := rfl

theorem code_halted (counter limit one : ℕ) (kernel : Program) (t : MachineState)
    (hp : t.pc=kernel.length+1) : Halted (code counter limit one kernel) t := by
  have h:=instruction_at_prefix
    (header counter limit kernel++kernel.map (relocateInstruction 1 (.indexAdd counter counter one 0))) [] .halt
  change (code counter limit one kernel)[t.pc]?=some .halt
  rw [hp]
  simpa only [code,embedProgram,header_length,List.length_append,List.length_map,Nat.add_comm,List.append_assoc,
    List.append_nil] using h

theorem kernel_execute (counter limit one : ℕ) (kernel : Program) (initial final : MachineState)
    (hp : initial.pc=1) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some final) (hh : Halted kernel final) :
    execute (code counter limit one kernel) ticks initial=some (relocateState 1 final) ∧
      (code counter limit one kernel)[(relocateState 1 final).pc]?=
        some (.indexAdd counter counter one 0) := by
  have hStart : relocateState (header counter limit kernel).length {initial with pc:=0}=initial := by
    rw [header_length]
    change {initial with pc:=1+0}=initial
    rw [Nat.add_zero,←hp]
  have hTrace:=embedProgram_execute (header counter limit kernel) kernel [.halt]
    (.indexAdd counter counter one 0) ticks {initial with pc:=0} final he
  have hFetch:=embedProgram_halt_target (header counter limit kernel) kernel [.halt]
    (.indexAdd counter counter one 0) final hh
  rw [hStart] at hTrace
  simpa only [code,header_length] using And.intro hTrace hFetch

end NLALocalIterationMixedMomentLoopCode
end
