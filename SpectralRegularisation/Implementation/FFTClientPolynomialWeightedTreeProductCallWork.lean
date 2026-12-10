module

/- Attributed source port of PolynomialWeightedTreeProductCallWork; original pinned source SHA256 89089e4829d3391208baf52a7f4814408bff5bbb34012628675776d2afb91054. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeProductCall
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAFFTClientPolynomialWeightedTreeProgram NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

theorem product_tree_execution (k m source weightsSource B : ℕ) (hk : 32 ≤ k) (points weights : ℕ → ℂ)
    (hPointBefore : source+2*m ≤ B) (hWeightsBefore : weightsSource+2*m ≤ B)
    (s : MachineState) (hpc : s.pc=address k 1) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hB : s.indices 17=B)
    (hPointWords : ∀ i<m, readComplex s.memory source i=points i)
    (hWeightWords : ∀ i<m, readComplex s.memory weightsSource i=weights i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 2 ∧
      ticks ≤ NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+1 ∧
      m ≤ 2^Nat.clog 2 m ∧ final.indices 2201=2^Nat.clog 2 m ∧ final.indices 2202=Nat.clog 2 m ∧
      final.indices 2205=2^Nat.clog 2 m+1 ∧
      final.indices 2206=levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ a≤Nat.clog 2 m, ∀ i<nodeCount (Nat.clog 2 m) a, ∀ c<coefficientCapacity a,
        readComplex final.memory (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c=
          (nodePolynomial m points a i).coeff c) ∧
      (∀ i<m, readComplex final.memory weightsSource i=weights i) ∧
      (∀ z, z<B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 2230≤r → final.indices r=s.indices r) ∧
      (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,ht,hCapacity,hL,hK,hNodes,hCount,hRoot,hRows,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialProductTreeRootExecution.rootProgram_correct k m source B hk points hPointBefore
      {s with pc := 0} rfl hM hSource hB hPointWords
  have hCall := execute_call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh
  refine ⟨ticks+1,callResult k 1 2 result,hCall,rfl,by omega,hCapacity,hL,hK,hCount,hRoot,hRows,?_,hm,hi,hr⟩
  intro i hi'
  exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory result.memory weightsSource m B
    (fun z hz => hm z (Or.inl hz)) hWeightsBefore i hi').trans (hWeightWords i hi')

end NLAFFTClientPolynomialWeightedTreeProductCall
