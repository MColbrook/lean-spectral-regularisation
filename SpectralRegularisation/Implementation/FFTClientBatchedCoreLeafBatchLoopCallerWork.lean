module

/- Attributed source port of BatchedCoreLeafBatchLoopCallerWork; original pinned source SHA256 6bf806443652891a407140e0ec937b4e094ae4a5f27d89afd54bb405af2f15c5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchLoopCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchCache
open NLAFFTClientBatchedCoreLeafBatchLoopProgram NLAFFTClientBatchedCoreLeafBatchLoopData NLAFFTClientBatchedCoreLeafBatchLoopExecution
variable {q R : ℕ}

theorem leafLoopProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootValid L) (s : MachineState) (hpc : s.pc=before.length) (hi : Inputs L s) :
    ∃ ticks t,execute (embedProgram before (leafLoopProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (leafLoopProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 3 ∧ Cached L t ∧ t.indices 24100=L.beta ∧
      ticks≤batches L*roundBudget K q R L+21 ∧ Updated L s.memory t.memory ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,24200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,hp,hc,hs,ht,hu,hm,hf,hi',hr⟩:=
    leafLoopProgram_correct K scheme hK hq L v initial rfl hi0
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,?_,hs,ht,hu,hm,hf,hi',hr⟩
  · simpa only [hStart] using embedProgram_execute before (leafLoopProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (leafLoopProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 3
    rw [hp]
  · exact cached_transfer L u _ hc (fun _ _ _ => rfl)

end NLAFFTClientBatchedCoreLeafBatchLoopCaller
