module

/- Attributed source port of PolynomialWeightedTreeCallsWork; original pinned source SHA256 935ce46c741d58a739d51aef20a2d57eaad9d03c9b29f95e75f933c4389d419f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAFFTClientPolynomialWeightedTreeProgram NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
open NLAPolynomialInterpolationTreeAlgebra

theorem leaf_execution (k m L source output stride : ℕ) (points weights : ℕ → ℂ)
    (hStride : 4≤stride) (hBefore : source+2*m≤output) (s : MachineState)
    (hpc : s.pc=address k 3) (hM : s.indices 2048=m) (hL : s.indices 2049=L)
    (hSource : s.indices 2050=source) (hOutput : s.indices 2051=output) (hStrideIndex : s.indices 2055=stride)
    (hWords : ∀ i<m, readComplex s.memory source i=weights i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 4 ∧ ticks≤27*L+9 ∧
      (∀ i<L, ∀ c<2, readComplex final.memory (output+i*stride) c=(weightedNode m points weights 0 i).coeff c) ∧
      (∀ z, z<output ∨ output+L*stride≤z → final.memory z=s.memory z) ∧
      (∀ r, 2060≤r → final.indices r=s.indices r) ∧
      (∀ r, 4≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hSourceFinal,hOutputFinal,hw,hm,hi,hr⟩ :=
    NLAPolynomialInterpolationLeafLoop.leafArrayProgram_correct m L source output stride weights hStride hBefore
      {s with pc := 0} rfl hM hL hSource hOutput hStrideIndex hWords
  refine ⟨ticks+1,callResult k 3 4 result,
    execute_call k 3 4 NLAPolynomialInterpolationLeafArray.leafArrayProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,?_,hm,hi,hr⟩
  intro i hi' c hc
  change readComplex result.memory (output+i*stride) c = _
  rw [hw i hi' c hc,NLAPolynomialInterpolationLeafRefinement.leafPolynomial_eq_weightedNode m i points weights]

theorem quotient_execution (k M : ℕ) (s : MachineState) (hpc : s.pc=address k 7)
    (hCount : s.indices 64=2*M) :
    ∃ final, execute (rootProgram k) (3*M+6) s=some final ∧ final.pc=address k 8 ∧
      final.indices 66=M ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r, r≠66 → r≠67 → r≠68 → r≠69 → final.indices r=s.indices r) := by
  obtain ⟨result,he,hh,hp,hM,hR,hm,hr,hi⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_correct 2 M 0 (by decide) (by decide) {s with pc := 0} rfl
      (by simpa only [Nat.add_zero] using hCount)
  exact ⟨callResult k 7 8 result,
    execute_call k 7 8 (NLAFixedNaturalQuotient.quotientProgram 2) (by decide) rfl s result hpc (3*M+5) he hh,
    rfl,hM,hm,hr,hi⟩

theorem parent_execution (k m h M weightedSource productSource output weightedStride productStride outputStride : ℕ)
    (hk : 32≤k) (points weights : ℕ → ℂ)
    (hWStride : 2*coefficientCapacity h≤weightedStride) (hPStride : 2*coefficientCapacity h≤productStride)
    (hOStride : NLAFFTClientPolynomialInterpolationLevelProgram.rowExtent k (coefficientCapacity h)≤outputStride)
    (hWBefore : weightedSource+2*M*weightedStride≤output) (hPBefore : productSource+2*M*productStride≤output)
    (s : MachineState) (hpc : s.pc=address k 9) (hM : s.indices 3000=M) (hCapacity : s.indices 3001=coefficientCapacity h)
    (hW : s.indices 3002=weightedSource) (hProduct : s.indices 3003=productSource) (hOutput : s.indices 3004=output)
    (hWStep : s.indices 3005=weightedStride) (hPStep : s.indices 3006=productStride) (hOStep : s.indices 3007=outputStride)
    (hWWords : ∀ i<2*M, ∀ c<coefficientCapacity h, readComplex s.memory (weightedSource+i*weightedStride) c=
      (weightedNode m points weights h i).coeff c)
    (hPWords : ∀ i<2*M, ∀ c<coefficientCapacity h, readComplex s.memory (productSource+i*productStride) c=
      (nodePolynomial m points h i).coeff c) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 10 ∧
      ticks≤M*(NLAFFTClientPolynomialInterpolationLevelProgram.rowClock k (coefficientCapacity h)+13)+12 ∧
      final.indices 3008=M ∧
      (∀ i<M, ∀ c<coefficientCapacity (h+1), readComplex final.memory (output+i*outputStride) c=
        (weightedNode m points weights (h+1) i).coeff c) ∧
      (∀ z, z<output ∨ output+M*outputStride≤z → final.memory z=s.memory z) ∧
      (∀ r, 3020≤r → final.indices r=s.indices r) ∧
      (∀ r, 32≤r → final.registers r=s.registers r) := by
  have hWidth : ((2^h : ℕ) : WithBot ℕ)≤((coefficientCapacity h : ℕ) : WithBot ℕ) := by
    exact_mod_cast (show 2^h≤coefficientCapacity h by simp [coefficientCapacity])
  obtain ⟨ticks,result,he,hh,hp,ht,hCounter,hw,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialInterpolationLevel.levelProgram_correct k (coefficientCapacity h) M weightedSource productSource output
      weightedStride productStride outputStride hk (by simp [coefficientCapacity])
      (weightedNode m points weights h) (nodePolynomial m points h)
      (by intro i hi;exact (weightedNode_degree m points weights h i).trans_le hWidth)
      (by intro i hi;exact nodePolynomial_degree m points h i)
      hWStride hPStride hOStride hWBefore hPBefore {s with pc := 0} rfl hM hCapacity hW hProduct hOutput
      hWStep hPStep hOStep hWWords hPWords
  refine ⟨ticks+1,callResult k 9 10 result,
    execute_call k 9 10 (NLAFFTClientPolynomialInterpolationLevelProgram.levelProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hCounter,?_,hm,hi,hr⟩
  intro i hi' c hc
  change readComplex result.memory (output+i*outputStride) c = _
  rw [coefficientCapacity_succ] at hc
  rw [hw i hi' c hc]
  congr 1
  simp only [weightedNode,NLAFFTClientPolynomialInterpolationParent.productNode_eq_actual_tree]

end NLAFFTClientPolynomialWeightedTreeCalls
