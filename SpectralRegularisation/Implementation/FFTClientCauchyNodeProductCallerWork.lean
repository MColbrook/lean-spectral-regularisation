module

/- Attributed source port of CauchyNodeProductCallerWork; original pinned source SHA256 cd3ecedc0bea7c4f2cd4bdcdd79cd2d0d9c72b1f98c1233434514cb716d89899. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyNodeProductExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyNodeProductCaller
open DeterministicSpectralRegularisation
open NLAFFTClientCauchyNodeProductExecution NLAFFTClientPolynomialCoefficientArrayView

theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (K n nodes output arena : ℕ) (hK : 32 ≤ K) (points : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=before.length) (h0 : s.indices 0=n) (h15 : s.indices 15=nodes)
    (h16 : s.indices 16=output) (h17 : s.indices 17=arena)
    (hSourceBefore : nodes+2*n ≤ output) (hOutputBefore : output+2*(n+1) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks t,execute (embedProgram before (nodeProgram K) after stop) ticks s=some t ∧
      (embedProgram before (nodeProgram K) after stop)[t.pc]?=some stop ∧
      ticks ≤ nodeClock K n ∧ t.indices 0=n+1 ∧ t.indices 15=output ∧ t.indices 16=output+2*(n+1) ∧
      rowPolynomial t.memory output (n+1) 0=NLAPolynomialProductTreeProduct.pointProduct n points ∧
      (NLAPolynomialProductTreeProduct.pointProduct n points).Monic ∧
      (NLAPolynomialProductTreeProduct.pointProduct n points).natDegree=n ∧
      (∀ z,(z<output ∨ output+2*(n+1) ≤ z) → (z<arena ∨ scratchEnd K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,cu,u0,u15,u16,uu,monic,degree,mu,iu,ru⟩:=nodeProgram_correct K n nodes output arena hK points
    initial rfl h0 h15 h16 h17 hSourceBefore hOutputBefore hPoints
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,u0,u15,u16,uu,monic,degree,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before (nodeProgram K) after stop ticks initial u eu
  · exact embedProgram_halt_target before (nodeProgram K) after stop u hu

end NLAFFTClientCauchyNodeProductCaller
