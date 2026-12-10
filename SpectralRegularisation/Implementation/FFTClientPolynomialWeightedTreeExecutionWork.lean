module

/- Attributed source port of PolynomialWeightedTreeExecutionWork; original pinned source SHA256 77ee83e20cfe7273ac08fe25bd0d4e9848ead10c2ef3dea1caf9604d03c7b417. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialWeightedTreeProgram NLAFFTClientPolynomialWeightedTreePrefix
open NLAFFTClientPolynomialWeightedTreeLoop NLAFFTClientPolynomialWeightedTreeInvariant
open NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
open NLAPolynomialInterpolationAlgebra NLAPolynomialInterpolationTreeAlgebra

def treeClock (k m : ℕ) : ℕ := NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
  27*(2^Nat.clog 2 m)+42+loopClock k (Nat.clog 2 m) 0 (Nat.clog 2 m)

theorem rootProgram_correct (k m source weightsSource B : ℕ) (hk : 32≤k) (points weights : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hWeightBefore : weightsSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hWeights : s.indices 16=weightsSource) (hB : s.indices 17=B)
    (hPointWords : ∀ i<m, readComplex s.memory source i=points i)
    (hWeightWords : ∀ i<m, readComplex s.memory weightsSource i=weights i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 12 ∧ ticks≤treeClock k m ∧ m≤2^Nat.clog 2 m ∧
      final.indices 3104=2^Nat.clog 2 m ∧ final.indices 3105=Nat.clog 2 m ∧
      final.indices 3113=1 ∧ final.indices 3114=2^Nat.clog 2 m+1 ∧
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
    hFinal.fixed.leaves,hFinal.fixed.depth,by rw [hFinal.nodes,nodeCount_last],hFinal.capacity,
    hFinal.weightedCursor,?_,hFinal.productCoefficients,hFinal.weightedCoefficients,
    hFinal.memory,hFinal.indices,hFinal.registers⟩
  intro c hc
  rw [hFinal.weightedCursor]
  have hw := hFinal.weightedCoefficients (Nat.clog 2 m) le_rfl 0 (by simp [nodeCount_last]) c
    (by simpa only [hFinal.capacity] using hc)
  simpa only [Nat.zero_mul,Nat.add_zero,weightedNode_eq_weightedProduct,activeSet_root m (Nat.clog 2 m) hSize] using hw

theorem rootProgram_length (k : ℕ) : (rootProgram k).length=address k 12+1 := by
  rw [root_split k 12 (by decide)]
  have hAfter : afterBlocks k 12=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length k 12 (by decide)]
  rfl

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source weightsSource B : ℕ) (hk : 32≤k) (points weights : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hWeightBefore : weightsSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hWeights : s.indices 16=weightsSource) (hB : s.indices 17=B)
    (hPointWords : ∀ i<m, readComplex s.memory source i=points i)
    (hWeightWords : ∀ i<m, readComplex s.memory weightsSource i=weights i) :
    ∃ ticks final, execute (embedProgram before (rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address k 12 ∧ ticks≤treeClock k m ∧ m≤2^Nat.clog 2 m ∧
      final.indices 3104=2^Nat.clog 2 m ∧ final.indices 3105=Nat.clog 2 m ∧
      final.indices 3113=1 ∧ final.indices 3114=2^Nat.clog 2 m+1 ∧
      final.indices 3116=levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=
        (weightedProduct (Finset.range m) points weights).coeff c) ∧
      (∀ z, z<B ∨ levelBase (weightedBase k B (Nat.clog 2 m)) (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)≤z →
        final.memory z=s.memory z) ∧
      (∀ r, 3140≤r → final.indices r=s.indices r) ∧
      (∀ r, 32≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hSize,hL,hK,hNodes,hCapacity,hRoot,hWords,hProducts,hWeighted,hm,hi,hr⟩ :=
    rootProgram_correct k m source weightsSource B hk points weights hPointBefore hWeightBefore initial rfl
      hM hSource hWeights hB hPointWords hWeightWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (rootProgram k) after stop t initial result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,embedProgram_halt_target before (rootProgram k) after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hSize,hL,hK,hNodes,hCapacity,hRoot,hWords,hm,hi,hr⟩

end NLAFFTClientPolynomialWeightedTreeExecution
