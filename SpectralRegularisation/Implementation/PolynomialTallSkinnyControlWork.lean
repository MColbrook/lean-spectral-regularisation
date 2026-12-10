module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTallSkinnyProgram NLAPolynomialTallSkinnyData
variable {q R : ℕ}

theorem setup_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute (tallSkinnyProgram K scheme) 28 s=some t ∧
      t.pc=address K scheme 1 ∧ Params L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,hp⟩:=program_correct setupAssignments initial rfl
  have hStart : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hExec:=execute_call K scheme 0 1 (program setupAssignments) (by decide)
    rfl s u hStart setupAssignments.length he hh
  have hInputs : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
  refine ⟨callResult K scheme 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  · apply params_transfer L u _ (setup_params L initial hInputs)
    intro _ _
    rfl
  · intro i hi
    change (run setupAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hWrites : ∀ a∈setupAssignments, destination a < 15200 := by
      simp [setupAssignments,destination]
    have hw:=hWrites a ha
    omega

theorem settings_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b < 24)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hKeeps : ∀ a∈args, ¬paramSlot (destination a))
    (hWrites : ∀ a∈args, destination a < 15200)
    (s : MachineState) (hpc : s.pc=address K scheme b) (hc : Params L s) :
    ∃ t, execute (tallSkinnyProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Params L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  have hParam (i : ℕ) (hi : paramSlot i) :
      (callResult K scheme b next u).indices i=s.indices i := by
    apply run_index_outside
    intro a ha hEq
    exact hKeeps a ha (by simpa only [hEq] using hi)
  have hHigh (i : ℕ) (hi : 15200 ≤ i) :
      (callResult K scheme b next u).indices i=s.indices i := by
    apply run_index_outside
    intro a ha
    have hw:=hWrites a ha
    omega
  exact ⟨callResult K scheme b next u,
    execute_call K scheme b next _ hb hBlock s u hpc _ he hh,rfl,
    params_transfer L s _ hc hParam,run_memory args _,run_reals args _,rfl,hHigh⟩

end NLAPolynomialTallSkinnyControl
