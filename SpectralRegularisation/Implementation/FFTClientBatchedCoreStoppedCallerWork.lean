module

/- Attributed source port of BatchedCoreStoppedCallerWork; original pinned source SHA256 72668d060a3031b660bf43946380e063cdfd1d099b83739edca4bdf0ac06650b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedRootStorage NLAFFTClientBatchedCoreStoppedRoot
open NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

theorem cached_relocate (L : Layout) (offset : ℕ) (u : MachineState) (h : RootCached L u) :
    RootCached L (relocateState offset u) :=
  ⟨h.order_eq,h.alpha_eq,h.beta_eq,h.channels_eq,h.precision_eq,h.weightCount_eq,
    h.outputCount_eq,h.shift_eq,h.mode_eq,h.weights_eq,h.left_eq,h.right_eq,h.output_eq,
    h.buffer_eq,h.arena_eq,h.zero_eq,h.one_eq,h.two_eq,h.slotWords_eq,h.commonBuffer_eq,h.leftWords_eq⟩

theorem stoppedProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (depth : ℕ) (hDepth : L.halfPrecision=2^depth)
    (s : MachineState) (hp : s.pc=before.length) (hi : Inputs L s) :
    ∃ ticks t,execute (embedProgram before (stoppedProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (stoppedProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 11 ∧ ticks ≤ rootClock K q R L depth ∧ RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,pu,ht,hc,hu,hm,hi',hr⟩:=
    stoppedProgram_correct K scheme hK hq L v depth hDepth initial rfl hi0
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,ht,cached_relocate L before.length u hc,hu,hm,hi',hr⟩
  · simpa only [hStart] using embedProgram_execute before (stoppedProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (stoppedProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 11
    rw [pu]

end NLAFFTClientBatchedCoreStoppedCaller
