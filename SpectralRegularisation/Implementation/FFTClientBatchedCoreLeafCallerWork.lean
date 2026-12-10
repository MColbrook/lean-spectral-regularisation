module

/- Attributed source port of BatchedCoreLeafCallerWork; original pinned source SHA256 fecbd68bf8dc2ab40bca5b7492ade6b4d0e6b0437e04a868052cc0e03d7b6a74. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductExecution
open NLAFFTClientBatchedCoreLeafExecution
variable {q R : ℕ}

theorem leafProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode≠0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (embedProgram before (twoProductProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (twoProductProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧
      t.indices 17=bufferEnd L ∧ Updated L s.memory t.memory ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,hp,hu,ht,out,hUpdated,hm,hf,hidx,hr⟩:=
    leafProgram_correct K scheme hK hq L hMode initial rfl hi0 v hOutArena
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,?_,ht,out,hUpdated,hm,hf,hidx,hr⟩
  · simpa only [hStart] using embedProgram_execute before (twoProductProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (twoProductProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 20
    rw [hp]
  · exact ready_transfer L u _ hu (fun _ _ => rfl)

end NLAFFTClientBatchedCoreLeafCaller
