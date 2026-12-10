module

/- Attributed higher-client port of ScalarCauchyWeightedTreePointersWork; original guarded
source SHA256 52e96631e2b2bc8901079b630cdb44e6e383dfd1b9b134c832fa565b485138b8. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyWeightedTreePointers
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialWeightedTreeProgram NLAFFTClientPolynomialWeightedTreePrefix
open NLAFFTClientPolynomialWeightedTreeLoop NLAFFTClientPolynomialWeightedTreeInvariant
open NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
open NLAPolynomialInterpolationAlgebra NLAPolynomialInterpolationTreeAlgebra
open NLAFFTClientPolynomialWeightedTreeExecution

theorem rootProgram_with_pointers (k m source weightsSource B : ℕ) (hk : 32 ≤ k) (points weights : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hWeightBefore : weightsSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hWeights : s.indices 16=weightsSource) (hB : s.indices 17=B)
    (hPointWords : ∀ i<m, readComplex s.memory source i=points i)
    (hWeightWords : ∀ i<m, readComplex s.memory weightsSource i=weights i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 12 ∧ ticks≤treeClock k m ∧ m≤2^Nat.clog 2 m ∧
      final.indices 3104=2^Nat.clog 2 m ∧ final.indices 3105=Nat.clog 2 m ∧
      final.indices 3113=1 ∧ final.indices 3114=2^Nat.clog 2 m+1 ∧
      final.indices 3115=levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      final.indices 3120=levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1) ∧
      final.indices 3116=levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=
        (weightedProduct (Finset.range m) points weights).coeff c) ∧
      (∀ a≤Nat.clog 2 m, ∀ i<nodeCount (Nat.clog 2 m) a, ∀ c<coefficientCapacity a,
        readComplex final.memory (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c=
          (nodePolynomial m points a i).coeff c) ∧
      (∀ a≤Nat.clog 2 m, ∀ i<nodeCount (Nat.clog 2 m) a, ∀ c<coefficientCapacity a,
        readComplex final.memory (levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) a+
          i*((2*(67*k+4))*coefficientCapacity a)) c=(weightedNode m points weights a i).coeff c) ∧
      (∀ z, z<B ∨ levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)≤z →
        final.memory z=s.memory z) ∧
      (∀ r, 3140≤r → final.indices r=s.indices r) ∧
      (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨tp,ready,hePrefix,hpReady,htPrefix,hSize,hReady⟩ :=
    prefix_execution k m source weightsSource B hk points weights hPointBefore hWeightBefore s hpc hM hSource hWeights hB
      hPointWords hWeightWords
  obtain ⟨tl,final,heLoop,hh,hp,htLoop,hFinal⟩ :=
    loop_execution s k m (Nat.clog 2 m) source weightsSource B (Nat.clog 2 m) 0 points weights hk (by omega)
      ready hpReady hReady
  have hTrace : execute (rootProgram k) (tp+tl) s=some final := by
    rw [execute_add,hePrefix,Option.bind_some,heLoop]
  refine ⟨tp+tl,final,hTrace,hh,hp,by dsimp only [treeClock];omega,hSize,
    hFinal.fixed.leaves,hFinal.fixed.depth,by rw [hFinal.nodes,nodeCount_last],hFinal.capacity,hFinal.productCursor,hFinal.nextWeightedCursor,
    hFinal.weightedCursor,?_,hFinal.productCoefficients,hFinal.weightedCoefficients,
    hFinal.memory,hFinal.indices,hFinal.registers⟩
  intro c hc
  rw [hFinal.weightedCursor]
  have hw := hFinal.weightedCoefficients (Nat.clog 2 m) le_rfl 0 (by simp [nodeCount_last]) c
    (by simpa only [hFinal.capacity] using hc)
  simpa only [Nat.zero_mul,Nat.add_zero,weightedNode_eq_weightedProduct,activeSet_root m (Nat.clog 2 m) hSize] using hw

end NLAFFTClientScalarCauchyWeightedTreePointers
