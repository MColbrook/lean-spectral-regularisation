module

/- Attributed source port of PolynomialProductTileControlWork; original pinned source SHA256 7093b16fadedd4a17b86e457be5781c4e5e2c93c252601a760aa27db97117046. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData
variable {q R : ℕ}

theorem setup_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute (productTileProgram K scheme) 31 s=some t ∧
      t.pc=address K scheme 1 ∧ Cached L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hExec:=execute_call K scheme 0 1 (program setupAssignments) (by decide)
    rfl s u hStart setupAssignments.length he hh
  have hInputs : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
  refine ⟨callResult K scheme 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  · exact cached_transfer L u _ (setup_cached L initial hInputs) (fun _ _ => rfl)
  · intro i hi
    change (run setupAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hWrites : ∀ a∈setupAssignments, destination a < 14100 := by
      simp [setupAssignments,destination]
    have hw:=hWrites a ha
    omega

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b < 9)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hWrites : ∀ a∈args, destination a < 14000)
    (s : MachineState) (hpc : s.pc=address K scheme b) (hc : Cached L s) :
    ∃ t, execute (productTileProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Cached L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 14000 ≤ i → t.indices i=s.indices i) := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  have hHigh (i : ℕ) (hi : 14000 ≤ i) :
      (callResult K scheme b next u).indices i=s.indices i := by
    apply run_index_outside
    intro a ha
    have hw:=hWrites a ha
    omega
  exact ⟨callResult K scheme b next u,
    execute_call K scheme b next _ hb hBlock s u hpc _ he hh,rfl,
    cached_transfer L s _ hc hHigh,run_memory args _,run_reals args _,rfl,hHigh⟩

end NLAFFTClientPolynomialProductTileControl
