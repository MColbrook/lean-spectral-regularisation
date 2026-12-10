module

/- Connect actual constant/zero ordinary leaf rows to the balanced weighted
   interpolation family. No prepared leaf table is an execution premise. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationLeafLoopWork
public import SpectralRegularisation.Implementation.PolynomialInterpolationTreeAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationLeafRefinement
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialInterpolationLeaf NLAPolynomialInterpolationLeafArray
open NLAPolynomialInterpolationTreeAlgebra

theorem leafPolynomial_eq_weightedNode (m j : ℕ) (points weights : ℕ → ℂ) :
    leafPolynomial (decide (j<m)) (weights j) = weightedNode m points weights 0 j := by
  by_cases hj : j<m <;> simp [leafPolynomial,weightedNode,hj]

theorem weighted_leaves_in_caller (before after : Program) (stop : Instruction)
    (m L source output stride : ℕ) (points weights : ℕ → ℂ) (hStride : 4 ≤ stride)
    (hBefore : source+2*m ≤ output) (s : MachineState) (hpc : s.pc = before.length)
    (hM : s.indices 2048 = m) (hL : s.indices 2049 = L)
    (hSource : s.indices 2050 = source) (hOutput : s.indices 2051 = output)
    (hRowStride : s.indices 2055 = stride)
    (hWeights : ∀ i < m, readComplex s.memory source i = weights i) :
    ∃ ticks final, execute (embedProgram before leafArrayProgram after stop) ticks s = some final ∧
      (embedProgram before leafArrayProgram after stop)[final.pc]? = some stop ∧
      ticks ≤ 27*L+8 ∧ final.pc = before.length+41 ∧
      (∀ i < L, ∀ c < 2, readComplex final.memory (output+i*stride) c =
        (weightedNode m points weights 0 i).coeff c) ∧
      (∀ i < m, readComplex final.memory source i = weights i) ∧
      (∀ z, z < output ∨ output+L*stride ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 2060 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,final,he,hStop,hp,ht,hCounter,hSourceFinal,hOutputFinal,hw,hm,hi,hr⟩ :=
    NLAPolynomialInterpolationLeafLoop.leafArrayProgram_in_caller before after stop m L source output stride
      weights hStride hBefore s hpc hM hL hSource hOutput hRowStride hWeights
  refine ⟨ticks,final,he,hStop,ht,hp,?_,?_,hm,hi,hr⟩
  · intro i hi' c hc
    rw [hw i hi' c hc,leafPolynomial_eq_weightedNode m i points weights]
  · intro i hi'
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory source m output
      (fun z hz => hm z (Or.inl hz)) hBefore i hi').trans (hWeights i hi')

end NLAPolynomialInterpolationLeafRefinement
