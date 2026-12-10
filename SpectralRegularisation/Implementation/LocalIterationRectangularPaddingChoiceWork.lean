module

public import SpectralRegularisation.Implementation.StructuredWordPaddingRootWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopCodeWork

@[expose] public section

/-! Ordinary conditional composition of two existing kernels. A real Nat
comparison and one real transfer instruction are charged on either branch.
The source Programs stay abstract; no machine dimensions enter this code. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRectangularPaddingChoice
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def size (yes no : Program) : ℕ := 1+yes.length+no.length

def header (counter limit : ℕ) (yes : Program) : Program :=
  [.indexBranchLT counter limit 1 (1+yes.length)]

def falsePrefix (counter limit : ℕ) (yes no : Program) : Program :=
  header counter limit yes++yes.map (relocateInstruction 1 (.copy 0 0 (size yes no)))

def code (counter limit : ℕ) (yes no : Program) : Program :=
  embedProgram (header counter limit yes) yes
    (no.map (relocateInstruction (1+yes.length) (.copy 0 0 (size yes no)))++[.halt])
    (.copy 0 0 (size yes no))

theorem header_length (counter limit : ℕ) (yes : Program) :
    (header counter limit yes).length=1 := rfl

theorem falsePrefix_length (counter limit : ℕ) (yes no : Program) :
    (falsePrefix counter limit yes no).length=1+yes.length := by
  simp [falsePrefix,header,Nat.add_comm]

theorem false_embedding (counter limit : ℕ) (yes no : Program) :
    code counter limit yes no=
      embedProgram (falsePrefix counter limit yes no) no [.halt]
        (.copy 0 0 (size yes no)) := by
  simp [code,falsePrefix,embedProgram,header_length,List.append_assoc]

theorem guard_at (counter limit : ℕ) (yes no : Program) :
    (code counter limit yes no)[0]?=
      some (.indexBranchLT counter limit 1 (1+yes.length)) := rfl

theorem code_halted (counter limit : ℕ) (yes no : Program)
    (s : MachineState) (hp : s.pc=size yes no) :
    Halted (code counter limit yes no) s := by
  have h:=instruction_at_prefix
    (header counter limit yes++
      yes.map (relocateInstruction 1 (.copy 0 0 (size yes no)))++
      no.map (relocateInstruction (1+yes.length) (.copy 0 0 (size yes no)))) [] .halt
  change (code counter limit yes no)[s.pc]?=some .halt
  rw [hp]
  simpa only [code,embedProgram,header_length,size,List.length_append,List.length_map,
    List.append_assoc,List.append_nil,Nat.add_assoc] using h

theorem execute_true (counter limit : ℕ) (yes no : Program)
    (initial final : MachineState) (hp : initial.pc=0)
    (hlt : initial.indices counter < initial.indices limit) (ticks : ℕ)
    (he : execute yes ticks {initial with pc:=0}=some final) (hh : Halted yes final) :
    execute (code counter limit yes no) (ticks+2) initial=
      some {final with pc:=size yes no} := by
  have hat : (code counter limit yes no)[initial.pc]?=
      some (.indexBranchLT counter limit 1 (1+yes.length)) := by rw [hp];rfl
  have hs : execute (code counter limit yes no) 1 initial=some {initial with pc:=1} := by
    simp [execute,step,hat,hlt]
  have hk:=embedded_kernel_then_jump (header counter limit yes) yes
    (no.map (relocateInstruction (1+yes.length) (.copy 0 0 (size yes no)))++[.halt])
    (size yes no) (ticks) {initial with pc:=0} final he hh
  have hStart : relocateState (header counter limit yes).length {initial with pc:=0}=
      {initial with pc:=1} := rfl
  rw [hStart] at hk
  rw [show ticks+2=1+(ticks+1) by omega,execute_add,hs,Option.bind_some]
  simpa only [code,relocateState] using hk

theorem execute_false (counter limit : ℕ) (yes no : Program)
    (initial final : MachineState) (hp : initial.pc=0)
    (hlt : ¬ initial.indices counter < initial.indices limit) (ticks : ℕ)
    (he : execute no ticks {initial with pc:=0}=some final) (hh : Halted no final) :
    execute (code counter limit yes no) (ticks+2) initial=
      some {final with pc:=size yes no} := by
  have hat : (code counter limit yes no)[initial.pc]?=
      some (.indexBranchLT counter limit 1 (1+yes.length)) := by rw [hp];rfl
  have hs : execute (code counter limit yes no) 1 initial=
      some {initial with pc:=1+yes.length} := by simp [execute,step,hat,hlt]
  have hk:=embedded_kernel_then_jump (falsePrefix counter limit yes no) no [.halt]
    (size yes no) ticks {initial with pc:=0} final he hh
  have hStart : relocateState (falsePrefix counter limit yes no).length {initial with pc:=0}=
      {initial with pc:=1+yes.length} := by
    simp only [falsePrefix_length,relocateState,Nat.add_zero]
  rw [hStart,←false_embedding] at hk
  rw [show ticks+2=1+(ticks+1) by omega,execute_add,hs,Option.bind_some]
  simpa only [relocateState] using hk

end NLALocalIterationRectangularPaddingChoice
end
