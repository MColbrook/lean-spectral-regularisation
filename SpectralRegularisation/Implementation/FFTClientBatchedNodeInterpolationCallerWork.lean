module

/- Attributed source port of BatchedNodeInterpolationCallerWork; original pinned source SHA256 89aac4ab93926203ba9fc3694b3caf763c4d7308b39648608710169fa1ad8cf0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientBatchedNodeInterpolationInvariant NLAFFTClientBatchedNodeInterpolationLoop
open NLAFFTClientPolynomialCoefficientArrayView

theorem batchProgram_in_caller (before after : Program) (stop : Instruction)
    (K rows n nodes values output arena : ℕ) (hK : 32 ≤ K)
    (points : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range n)))
    (s : MachineState) (hp : s.pc=before.length) (h0 : s.indices 0=rows) (h1 : s.indices 1=n)
    (h15 : s.indices 15=nodes) (h16 : s.indices 16=values) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : values+rows*(2*n) ≤ output)
    (hOutputBefore : output+rows*(2*n) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks t,execute (embedProgram before (batchProgram K) after stop) ticks s=some t ∧
      (embedProgram before (batchProgram K) after stop)[t.pc]?=some stop ∧
      ticks ≤ batchClock K rows n ∧ t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*n) ∧
      (∀ row<rows,rowPolynomial t.memory output n row=rowInterpolant n values row points s.memory) ∧
      (∀ z,(z<output ∨ output+rows*(2*n) ≤ z) →
        (z<arena ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,34700 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,_pc,cu,u0,u1,u15,u16,uu,mu,iu,ru⟩:=batchProgram_correct K rows n nodes values output arena
    hK points hDistinct initial rfl h0 h1 h15 h16 h17 h18 hNodeBefore hValuesBefore hOutputBefore hPoints
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,u0,u1,u15,u16,uu,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before (batchProgram K) after stop ticks initial u eu
  · exact embedProgram_halt_target before (batchProgram K) after stop u hu

end NLAFFTClientBatchedNodeInterpolationCaller
