module

/- Attributed source port of BatchedCoreFirstKernelCallerWork; original pinned source SHA256 2eaedd0d3bdf8fb302a7e9174d92d181b5cbaadd309ca1d5f21ebd1927c7f889. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelPrefixWork

@[expose] public section

/-! Caller interface for the closed shared first-product kernel. The C1
polynomials and retained padded RHS table are derived from original words. -/
noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreFirstKernelCode NLAFFTClientBatchedCoreFirstKernelPrefix
open NLAFFTClientBatchedCoreFirstProductModel NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

theorem firstKernelProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode=0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : FirstValid L) :
    ∃ ticks t, execute (embedProgram before (firstKernelProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (firstKernelProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 15 ∧ Ready L t ∧ ticks ≤ prefixClock K q R L ∧
      (∀ row<chunks L,∀ col<L.channels,
        rowPolynomial t.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=
          firstProduct L s.memory row col) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
        ((rightLayout L).outRows*(rightLayout L).outCols) ∧
      (∀ z, z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) ∧
      FirstMemoryFrame K q R L s.memory t.memory := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,he,hh,hp,hu,ht,hc,hw,hm,hidx,hr,hframe⟩:=
    firstKernelProgram_correct K scheme hK hq L hMode initial rfl hi0 v
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,?_,ht,hc,hw,hm,hidx,hr,hframe⟩
  · simpa only [hStart] using
      embedProgram_execute before (firstKernelProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (firstKernelProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 15
    rw [hp]
  · exact ready_transfer L u _ hu (fun _ _ => rfl)

end NLAFFTClientBatchedCoreFirstKernelCaller
