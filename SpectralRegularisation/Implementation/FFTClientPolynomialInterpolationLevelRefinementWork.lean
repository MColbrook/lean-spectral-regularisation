module

/- Attributed source port of PolynomialInterpolationLevelRefinementWork; original pinned source SHA256 1a253cfaf650181ab512a0b328a63108fd162bf10ea36c514ca1a61f1f1ac41a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLevelWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLevelRefinement
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialInterpolationTreeAlgebra NLAPolynomialProductTreeAlgebra
open NLAFFTClientPolynomialInterpolationLevelProgram

theorem weighted_level_in_caller (before after : Program) (stop : Instruction)
    (k m h M weightedSource productSource output weightedStride productStride outputStride : ℕ)
    (hk : 32 ≤ k) (points weights : ℕ → ℂ)
    (hWStride : 2*(2^h+1) ≤ weightedStride) (hPStride : 2*(2^h+1) ≤ productStride)
    (hOStride : rowExtent k (2^h+1) ≤ outputStride)
    (hWBefore : weightedSource+2*M*weightedStride ≤ output) (hPBefore : productSource+2*M*productStride ≤ output)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 3000=M) (hCapacity : s.indices 3001=2^h+1)
    (hW : s.indices 3002=weightedSource) (hProduct : s.indices 3003=productSource) (hOutput : s.indices 3004=output)
    (hWStep : s.indices 3005=weightedStride) (hPStep : s.indices 3006=productStride) (hOStep : s.indices 3007=outputStride)
    (hWWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (weightedSource+i*weightedStride) c =
      (weightedNode m points weights h i).coeff c)
    (hPWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (productSource+i*productStride) c =
      (nodePolynomial m points h i).coeff c) :
    ∃ ticks final, execute (embedProgram before (levelProgram k) after stop) ticks s = some final ∧
      (embedProgram before (levelProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+((rowCode k).length+22) ∧ ticks ≤ M*(rowClock k (2^h+1)+13)+11 ∧
      final.indices 3008=M ∧
      (∀ i < M, ∀ c < 2^(h+1)+1, readComplex final.memory (output+i*outputStride) c =
        (weightedNode m points weights (h+1) i).coeff c) ∧
      (∀ z, z < output ∨ output+M*outputStride ≤ z → final.memory z=s.memory z) ∧
      (∀ r, 3020 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=s.registers r) := by
  have hWidth : ((2^h : ℕ) : WithBot ℕ) ≤ ((2^h+1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.le_succ (2^h)
  obtain ⟨ticks,final,he,hStop,hp,ht,hCount,hw,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialInterpolationLevel.levelProgram_in_caller before after stop k (2^h+1) M weightedSource
      productSource output weightedStride productStride outputStride hk (by positivity)
      (weightedNode m points weights h) (nodePolynomial m points h)
      (by intro i hi;exact (weightedNode_degree m points weights h i).trans_le hWidth)
      (by intro i hi;exact nodePolynomial_degree m points h i)
      hWStride hPStride hOStride hWBefore hPBefore s hpc hM hCapacity hW hProduct hOutput
      hWStep hPStep hOStep hWWords hPWords
  rw [NLAPolynomialProductTreeAlgebra.parent_capacity h] at hw
  refine ⟨ticks,final,he,hStop,hp,ht,hCount,?_,hm,hi,hr⟩
  intro i hi' c hc
  rw [hw i hi' c hc]
  congr 1
  simp only [weightedNode,NLAFFTClientPolynomialInterpolationParent.productNode_eq_actual_tree]

end NLAFFTClientPolynomialInterpolationLevelRefinement
