module

public import SpectralRegularisation.Implementation.StructuredGeneratorColumnProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorColumnSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredGeneratorColumnProgram

theorem Inputs.transfer (n N w source output : ℕ) {s t : MachineState}
    (h : Inputs n N w source output s) (hi : ∀ i, 6500 ≤ i → t.indices i=s.indices i) :
    Inputs n N w source output t :=
  ⟨(hi 6500 (by decide)).trans h.old_rows,(hi 6501 (by decide)).trans h.new_rows,
    (hi 6502 (by decide)).trans h.width,(hi 6503 (by decide)).trans h.source_eq,
    (hi 6504 (by decide)).trans h.output_eq⟩

theorem Caches.transfer (n N w source output : ℕ) {s t : MachineState}
    (h : Caches n N w source output s) (hi : ∀ i, 6500 ≤ i → t.indices i=s.indices i) :
    Caches n N w source output t :=
  ⟨Inputs.transfer n N w source output h.toInputs hi,
    (hi 6505 (by decide)).trans h.copy_eq,(hi 6506 (by decide)).trans h.padded_eq,
    (hi 6507 (by decide)).trans h.finish_eq,(hi 6508 (by decide)).trans h.old_words,
    (hi 6509 (by decide)).trans h.new_words,(hi 6520 (by decide)).trans h.zero⟩

theorem argument_frame (args : List Assignment) (hLow : ∀ a∈args,destination a<6500)
    (s : MachineState) (i : ℕ) (hi : 6500 ≤ i) :
    (run args {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hDst := hLow a ha
  omega

theorem first_values (n N w source output : ℕ) (s : MachineState) (h : Caches n N w source output s) :
    NLARectangularConjugateTranspose.Inputs w n source (transposeCopy n N w source output)
      (run firstArguments {s with pc:=0}) ∧
    Caches n N w source output (run firstArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [firstArguments,run,applyAssignment,value,destination,h.old_rows,h.width,h.source_eq,h.copy_eq,h.zero]
  · exact Caches.transfer n N w source output h
      (argument_frame firstArguments (by decide) s)

theorem row_values (n N w source output : ℕ) (s : MachineState) (h : Caches n N w source output s) :
    NLAStructuredWordPaddingProgram.Inputs (2*n*w) (2*N*w) (transposeCopy n N w source output) (paddedCopy n N w source output)
      (run rowArguments {s with pc:=0}) ∧
    Caches n N w source output (run rowArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [rowArguments,run,applyAssignment,value,destination,h.old_words,h.new_words,h.copy_eq,h.padded_eq,h.zero]
  · exact Caches.transfer n N w source output h
      (argument_frame rowArguments (by decide) s)

theorem last_values (n N w source output : ℕ) (s : MachineState) (h : Caches n N w source output s) :
    NLARectangularConjugateTranspose.Inputs N w (paddedCopy n N w source output) output
      (run lastArguments {s with pc:=0}) ∧
    Caches n N w source output (run lastArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [lastArguments,run,applyAssignment,value,destination,h.new_rows,h.width,h.padded_eq,h.output_eq,h.zero]
  · exact Caches.transfer n N w source output h
      (argument_frame lastArguments (by decide) s)

end NLAStructuredGeneratorColumnSetup

