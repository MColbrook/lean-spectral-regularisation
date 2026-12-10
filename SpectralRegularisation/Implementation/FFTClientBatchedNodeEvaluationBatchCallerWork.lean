module

/- Attributed source port of BatchedNodeEvaluationBatchCallerWork; original pinned source SHA256 debefbc523b94917cb39c6e7b55095fabd11056365421db00f4282d47b744555. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchCaller
open DeterministicSpectralRegularisation NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedNodeEvaluationBatchProgram NLAFFTClientBatchedNodeEvaluationBatchLoop

theorem batchProgram_in_caller (before after : Program) (stop : Instruction)
    (K rows count points source nodes output arena : ℕ) (hK : 32 ≤ K) (nodeValues : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=before.length)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=count) (h2 : s.indices 2=points)
    (h15 : s.indices 15=source) (h16 : s.indices 16=nodes) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hSourceBefore : source+rows*(2*count) ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+rows*(2*points) ≤ arena)
    (hNodes : ∀ i<points,NLAPolynomialDegree.readComplex s.memory nodes i=nodeValues i) :
    ∃ ticks t,execute (embedProgram before (batchProgram K) after stop) ticks s=some t ∧
      (embedProgram before (batchProgram K) after stop)[t.pc]?=some stop ∧
      ticks ≤ batchClock K rows count points ∧ t.indices 0=rows ∧ t.indices 1=count ∧ t.indices 2=points ∧
      t.indices 15=output ∧ t.indices 16=output+rows*(2*points) ∧
      (∀ row<rows,∀ i<points,NLAPolynomialDegree.readComplex t.memory output (row*points+i)=
        (rowPolynomial s.memory source count row).eval (nodeValues i)) ∧
      (∀ z,(z<output ∨ output+rows*(2*points) ≤ z) →
        (z<arena ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K count points arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35800 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,_pu,cu,u0,u1,u2,u15,u16,valuesU,mu,iu,ru⟩:=batchProgram_correct
    K rows count points source nodes output arena hK nodeValues initial rfl h0 h1 h2 h15 h16 h17 h18
      hSourceBefore hNodeBefore hOutputBefore hNodes
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,u0,u1,u2,u15,u16,valuesU,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before (batchProgram K) after stop ticks initial u eu
  · exact embedProgram_halt_target before (batchProgram K) after stop u hu

end NLAFFTClientBatchedNodeEvaluationBatchCaller
