module

/- Attributed source port of BatchedCorePackedLeafCallerWork; original pinned source SHA256 66445cc2547c467ad40761884e380c02269cd6bb851200d470f597d4acb3ad5b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCorePackedLeafExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCorePackedLeafCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafRepackCache
open NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCorePackedLeafProgram NLAFFTClientBatchedCorePackedLeafData
open NLAFFTClientBatchedCorePackedLeafExecution
variable {q R : ℕ}

theorem packedLeafProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootValid (leafLayout L))
    (hLeft : L.left+leftRows L*(2*L.halfPrecision)≤L.buffer)
    (hRight : L.right+rightRows L*(2*L.halfPrecision)≤L.buffer)
    (hWeights : L.weights+2*(L.alpha*L.weightCount)≤L.buffer)
    (s : MachineState) (hpc : s.pc=before.length) (hi : Inputs L s) :
    ∃ ticks t,execute (embedProgram before (packedLeafProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (packedLeafProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 2 ∧ ticks≤closedClock K q R L ∧ Ready L t ∧
      t.indices 24100=L.beta ∧ PackedUpdated L s.memory t.memory ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,hp,ht,hReady,hs,hu,hm,hf,hi',hr⟩:=
    packedLeafProgram_correct K scheme hK hq L v hLeft hRight hWeights initial rfl hi0
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,ht,?_,hs,hu,hm,hf,hi',hr⟩
  · simpa only [hStart] using embedProgram_execute before (packedLeafProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (packedLeafProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 2
    rw [hp]
  · exact ready_transfer L u _ hReady (fun _ _ => rfl)

end NLAFFTClientBatchedCorePackedLeafCaller
