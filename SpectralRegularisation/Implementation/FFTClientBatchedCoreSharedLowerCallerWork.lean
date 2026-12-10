module

/- Attributed source port of BatchedCoreSharedLowerCallerWork; original pinned source SHA256 7bb6c90b78eee12afb08d8e58f866d5bdb47f5ced7c4dc5d79674bd8bfd94b54. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreSharedLowerExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreSharedLowerCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchCache
open NLAFFTClientBatchedCoreFirstProductModel NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedCoreSharedLowerProgram NLAFFTClientBatchedCoreSharedLowerExecution
variable {q R : ℕ}

theorem sharedLowerProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode=0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (embedProgram before (sharedLowerProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (sharedLowerProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      Updated L s.memory t.memory ∧
      (∀ row<chunks L,∀ col<L.channels,
        rowPolynomial t.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=
          firstProduct L s.memory row col) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
        ((rightLayout L).outRows*(rightLayout L).outCols) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,hp,hu,hs,ht,hupdated,hfirst,hw,hm,hframe,hidx,hr⟩:=
    sharedLowerProgram_correct K scheme hK hq L hMode initial rfl hi0 v
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,?_,hs,ht,hupdated,hfirst,hw,hm,hframe,hidx,hr⟩
  · simpa only [hStart] using
      embedProgram_execute before (sharedLowerProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (sharedLowerProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 2
    rw [hp]
  · exact cached_transfer L u _ hu (fun _ _ _ => rfl)

end NLAFFTClientBatchedCoreSharedLowerCaller
