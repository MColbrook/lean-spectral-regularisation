module

public import SpectralRegularisation.Implementation.StructuredInversePaddingProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInversePaddingProgram NLAStructuredInverseDFSLayout

theorem Inputs.transfer (n N w a u v nodes base : ℕ) {s t : MachineState}
    (h : Inputs n N w a u v nodes base s) (hi : ∀ i, 6700 ≤ i → t.indices i=s.indices i) :
    Inputs n N w a u v nodes base t :=
  ⟨(hi 6700 (by decide)).trans h.old_order,(hi 6701 (by decide)).trans h.new_order,
    (hi 6702 (by decide)).trans h.width,(hi 6703 (by decide)).trans h.a_eq,
    (hi 6704 (by decide)).trans h.u_eq,(hi 6705 (by decide)).trans h.v_eq,
    (hi 6706 (by decide)).trans h.nodes_eq,(hi 6707 (by decide)).trans h.base_eq⟩

theorem Caches.transfer (n N w a u v nodes base : ℕ) {s t : MachineState}
    (h : Caches n N w a u v nodes base s) (hi : ∀ i, 6700 ≤ i → t.indices i=s.indices i) :
    Caches n N w a u v nodes base t :=
  ⟨Inputs.transfer n N w a u v nodes base h.toInputs hi,
    (hi 6708 (by decide)).trans h.u_output,(hi 6709 (by decide)).trans h.v_output,
    (hi 6712 (by decide)).trans h.node_output,(hi 6725 (by decide)).trans h.old_words,
    (hi 6723 (by decide)).trans h.new_words,(hi 6710 (by decide)).trans h.zero⟩

theorem argument_frame (args : List Assignment) (hLow : ∀ a∈args,destination a<6700)
    (s : MachineState) (i : ℕ) (hi : 6700 ≤ i) :
    (run args {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hDst := hLow a ha
  omega

theorem a_values (n N w a u v nodes base : ℕ) (s : MachineState)
    (h : Caches n N w a u v nodes base s) :
    let t := run aArguments {s with pc:=0}
    (t.indices 1100=n ∧ t.indices 1101=N ∧ t.indices 1102=a ∧ t.indices 1103=base) ∧
      Caches n N w a u v nodes base t := by
  constructor
  · simp [aArguments,run,applyAssignment,value,destination,h.old_order,h.new_order,h.a_eq,h.base_eq,h.zero]
  · exact Caches.transfer n N w a u v nodes base h (argument_frame aArguments (by decide) s)

theorem u_values (n N w a u v nodes base : ℕ) (s : MachineState)
    (h : Caches n N w a u v nodes base s) :
    NLAStructuredWordPaddingProgram.Inputs (2*n*w) (2*N*w) u (inputU N w base)
      (run uArguments {s with pc:=0}) ∧
    Caches n N w a u v nodes base (run uArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [uArguments,run,applyAssignment,value,destination,h.old_words,h.new_words,h.u_eq,h.u_output,h.zero]
  · exact Caches.transfer n N w a u v nodes base h (argument_frame uArguments (by decide) s)

theorem v_values (n N w a u v nodes base : ℕ) (s : MachineState)
    (h : Caches n N w a u v nodes base s) :
    NLAStructuredGeneratorColumnProgram.Inputs n N w v (inputV N w base)
      (run vArguments {s with pc:=0}) ∧
    Caches n N w a u v nodes base (run vArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [vArguments,run,applyAssignment,value,destination,h.old_order,h.new_order,h.width,h.v_eq,h.v_output,h.zero]
  · exact Caches.transfer n N w a u v nodes base h (argument_frame vArguments (by decide) s)

theorem node_values (n N w a u v nodes base : ℕ) (s : MachineState)
    (h : Caches n N w a u v nodes base s) :
    NLAStructuredNodeExtensionProgram.Inputs n N nodes (inputNodes N w base)
      (run nodeArguments {s with pc:=0}) ∧
    Caches n N w a u v nodes base (run nodeArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [nodeArguments,run,applyAssignment,value,destination,h.old_order,h.new_order,h.nodes_eq,h.node_output,h.zero]
  · exact Caches.transfer n N w a u v nodes base h (argument_frame nodeArguments (by decide) s)

end NLAStructuredInversePaddingSetup
