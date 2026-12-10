module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryLayoutWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseArbitraryProgram NLAStructuredInverseArbitraryLayout

theorem argument_frame (args : List Assignment) (hLow : ∀ a∈args,destination a<6900)
    (s : MachineState) (i : ℕ) (hi : 6900 ≤ i) :
    (run args {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hDst := hLow a ha
  omega

theorem padding_values (n N w level a u v nodes output : ℕ) (s : MachineState)
    (h : Caches n N w level a u v nodes output s) :
    NLAStructuredInversePaddingProgram.Inputs n N w a u v nodes (freshBase n w level a u v nodes output)
      (run paddingArguments {s with pc:=0}) ∧
    Caches n N w level a u v nodes output (run paddingArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [paddingArguments,run,applyAssignment,value,destination,h.order,h.width,
      h.matrix_eq,h.left_eq,h.right_eq,h.nodes_eq,h.output_eq,h.capacity,h.base_eq,h.zero]
  · exact Caches.transfer n N w level a u v nodes output h
      (argument_frame paddingArguments (by decide) s)

theorem root_values (n N w level a u v nodes output : ℕ) (s : MachineState)
    (h : Caches n N w level a u v nodes output s) :
    NLAStructuredInverseDFSRootProgram.Inputs N w (freshBase n w level a u v nodes output)
      (rawEnd n w a u v nodes output) (run rootArguments {s with pc:=0}) ∧
    Caches n N w level a u v nodes output (run rootArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [rootArguments,run,applyAssignment,value,destination,h.capacity,h.width,h.base_eq,h.cursor,h.zero]
  · exact Caches.transfer n N w level a u v nodes output h
      (argument_frame rootArguments (by decide) s)

theorem crop_values (n N w level a u v nodes output : ℕ) (s : MachineState)
    (h : Caches n N w level a u v nodes output s) :
    let t := run cropArguments {s with pc:=0}
    (t.indices 1400=n ∧ t.indices 1401=n ∧ t.indices 1402=N ∧
      t.indices 1403=freshBase n w level a u v nodes output ∧ t.indices 1404=output) ∧
    Caches n N w level a u v nodes output t := by
  constructor
  · simp [cropArguments,run,applyAssignment,value,destination,h.order,h.capacity,h.base_eq,h.output_eq,h.zero]
  · exact Caches.transfer n N w level a u v nodes output h
      (argument_frame cropArguments (by decide) s)

end NLAStructuredInverseArbitraryArguments
