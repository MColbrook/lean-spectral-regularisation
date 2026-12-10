module

/- Attributed source port of BatchedCoreStoppedPreparationWork; original pinned source SHA256 3103348041d84c0e8b6a1a6973061c63992be8051a66ade094c7a4486f81a961. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedControlWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedControl
variable {q R : ℕ}

theorem root_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute (stoppedProgram K scheme) 33 s=some t ∧ t.pc=address K scheme 1 ∧
      Progress L 0 L.channels L.halfPrecision L.shift L.left L.right t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let a:=run rootAssignments initial
  let t:=callResult K scheme 0 1 a
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  have hp : s.pc=address K scheme 0 :=by simpa [address] using hpc
  have he:=assignments_execute K scheme 0 1 rootAssignments (by decide) rfl s hp
  refine ⟨t,he,rfl,?_,run_memory rootAssignments initial,run_reals rootAssignments initial,?_⟩
  · exact progress_transfer L 0 L.channels L.halfPrecision L.shift L.left L.right a t
      (initial_values L initial hi0) (fun _ _ => rfl)
  · intro i his
    change (run rootAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈rootAssignments,destination a<27000 := by simp [rootAssignments,destination]
    have hd:=hw a ha
    omega

end NLAFFTClientBatchedCoreStoppedPreparation
