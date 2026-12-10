module

public import SpectralRegularisation.Implementation.RootRecursiveCoreProgramWork

@[expose] public section

/-! Actual two-instruction fixed guards in the root dispatcher.
Every guard materializes its comparison constant and performs an ordinary
branch. No unprotected constant is assumed to survive a child/kernel call.
The guarded state changes only its PC and private Nat33524. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveCoreControl
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootRecursiveCoreProgram

def branched (s : MachineState) (reg bound yes no : ℕ) : MachineState :=
  MachineState.mk (if s.indices reg<bound then yes else no)
    s.registers (Function.update s.indices 33524 bound) s.memory

theorem literal_branch_execute (p : Program) (s : MachineState)
    (reg bound yes no : ℕ) (hReg : reg≠33524)
    (h0 : p[s.pc]?=some (.indexLiteral 33524 bound (s.pc+1)))
    (h1 : p[s.pc+1]?=some (.indexBranchLT reg 33524 yes no)) :
    execute p 2 s=some (branched s reg bound yes no) := by
  let mid : MachineState:={s with pc:=s.pc+1,indices:=Function.update s.indices 33524 bound}
  have hFirst : execute p 1 s=some mid := by simp [execute,step,h0,mid]
  have hFetch : p[mid.pc]?=some (.indexBranchLT reg 33524 yes no) := by
    simpa only [mid] using h1
  have hLast : execute p 1 mid=some (branched s reg bound yes no) := by
    by_cases hc : s.indices reg<bound
    · have hLess : mid.indices reg<mid.indices 33524 := by simpa [mid,hReg] using hc
      simpa [branched,mid,hc] using branch_lt_execute p mid reg 33524 yes no hFetch hLess
    · have hGe : ¬mid.indices reg<mid.indices 33524 := by simpa [mid,hReg] using hc
      simpa [branched,mid,hc] using branch_ge_execute p mid reg 33524 yes no hFetch hGe
  rw [show 2=1+1 from rfl,execute_add,hFirst,Option.bind_some]
  exact hLast

theorem assembled_literal_branch (stages : List Fragment)
    (j reg bound yes no : ℕ) (hj : j<stages.length)
    (hPart : stages[j]=literalBranchFragment reg bound yes no)
    (s : MachineState) (hpc : s.pc=fragmentOffset stages j) (hReg : reg≠33524) :
    execute (assemble stages) 2 s=
      some (branched s reg bound (fragmentOffset stages yes) (fragmentOffset stages no)) := by
  obtain ⟨before,after,hProgram,hLength⟩:=assemble_fragment stages j hj
  rw [hPart] at hProgram
  have hp : assemble stages=before++[
      .indexLiteral 33524 bound (fragmentOffset stages j+1),
      .indexBranchLT reg 33524 (fragmentOffset stages yes) (fragmentOffset stages no)]++after := by
    simpa [literalBranchFragment] using hProgram
  apply literal_branch_execute _ _ _ _ _ _ hReg
  · rw [hpc,hp,←hLength]
    simpa [List.append_assoc] using instruction_at_prefix before
      ([.indexBranchLT reg 33524 (fragmentOffset stages yes) (fragmentOffset stages no)]++after)
      (.indexLiteral 33524 bound (before.length+1))
  · have h:=instruction_at_prefix
      (before++[.indexLiteral 33524 bound (fragmentOffset stages j+1)]) after
      (.indexBranchLT reg 33524 (fragmentOffset stages yes) (fragmentOffset stages no))
    simpa [hp,hpc,List.length_append,hLength,List.append_assoc] using h

theorem branched_frames (s : MachineState) (reg bound yes no : ℕ) :
    (branched s reg bound yes no).memory=s.memory ∧
      (branched s reg bound yes no).registers=s.registers ∧
      (∀ i,i≠33524 → (branched s reg bound yes no).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  change Function.update s.indices 33524 bound i=s.indices i
  exact Function.update_of_ne hi _ _

theorem degree_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 1) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 0 2 (label radix power 2) (label radix power 3)) := by
  exact assembled_literal_branch (parts radix power) 1 0 2 2 3
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem size_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 4) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 0 201 (label radix power 5) (label radix power 6)) := by
  exact assembled_literal_branch (parts radix power) 4 0 201 5 6
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem child_tag_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 10) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 32011 2 (label radix power 11) (label radix power 14)) := by
  exact assembled_literal_branch (parts radix power) 10 32011 2 11 14
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem merge_tag_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 17) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 32011 2 (label radix power 18) (label radix power 19)) := by
  exact assembled_literal_branch (parts radix power) 17 32011 2 18 19
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem top_phase_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 20) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 33000 1 (label radix power 23) (label radix power 21)) := by
  exact assembled_literal_branch (parts radix power) 20 33000 1 23 21
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem derivative_phase_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 21) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 33000 2 (label radix power 7) (label radix power 22)) := by
  exact assembled_literal_branch (parts radix power) 21 33000 2 7 22
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

theorem factor_phase_guard (radix power : ℕ) (s : MachineState)
    (hpc : s.pc=label radix power 22) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 s=
      some (branched s 33000 3 (label radix power 12) (label radix power 15)) := by
  exact assembled_literal_branch (parts radix power) 22 33000 3 12 15
    (by rw [parts_length];decide) (by rfl) s hpc (by decide)

end NLARootRecursiveCoreControl
end
