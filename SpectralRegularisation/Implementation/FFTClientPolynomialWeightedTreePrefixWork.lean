module

/- Attributed source port of PolynomialWeightedTreePrefixWork; original pinned source SHA256 955ffbdf20f71f59d7ab0585b5140ea4a636098228b131b5d9ff448cad7de2f9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialWeightedTreeProgram NLAFFTClientPolynomialWeightedTreeSetup
open NLAFFTClientPolynomialWeightedTreeProductCall NLAFFTClientPolynomialWeightedTreeCalls
open NLAFFTClientPolynomialWeightedTreeInvariant NLAPolynomialProductTreeLayout
open NLAPolynomialProductTreeAlgebra NLAPolynomialInterpolationTreeAlgebra

theorem prefix_execution (k m source weightsSource B : ℕ) (hk : 32≤k) (points weights : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hWeightBefore : weightsSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hWeights : s.indices 16=weightsSource) (hB : s.indices 17=B)
    (hPointWords : ∀ i<m, readComplex s.memory source i=points i)
    (hWeightWords : ∀ i<m, readComplex s.memory weightsSource i=weights i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 5 ∧
      ticks≤NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+27*(2^Nat.clog 2 m)+42 ∧
      m≤2^Nat.clog 2 m ∧
      TreeInvariant s k m (Nat.clog 2 m) source weightsSource B points weights 0 final := by
  let K := Nat.clog 2 m
  let D := 67*k+4
  let E := weightedBase k B K
  let cached := prepared k 0 1 cacheAssignments s
  have heCache : execute (rootProgram k) 6 s=some cached :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  have hCacheV := cache_values {s with pc := 0}
  have hCacheMemory : cached.memory=s.memory := setup_memory k 0 1 cacheAssignments s
  have hCacheInput (r : ℕ) (hr : r=0 ∨ r=15 ∨ r=17) : cached.indices r=s.indices r := by
    apply setup_index
    rcases hr with rfl|rfl|rfl <;> simp [cacheAssignments,NLANaturalIndexCode.destination]
  obtain ⟨tp,product,heProduct,hpProduct,htProduct,hSize,hL,hK,hRootCapacity,hRootPointer,hRows,hWeightsProduct,
      hmProduct,hiProduct,hrProduct⟩ := product_tree_execution k m source weightsSource B hk points weights
    hPointBefore hWeightBefore cached rfl ((hCacheInput 0 (Or.inl rfl)).trans hM)
    ((hCacheInput 15 (Or.inr (Or.inl rfl))).trans hSource)
    ((hCacheInput 17 (Or.inr (Or.inr rfl))).trans hB)
    (by simpa only [hCacheMemory] using hPointWords) (by simpa only [hCacheMemory] using hWeightWords)
  have hEnd : product.indices 2206+D*product.indices 2205=E := by
    rw [hRootPointer,hRootCapacity]
    dsimp only [E,weightedBase,D,K]
    rw [levelBase_succ,nodeCount_last]
    simp only [coefficientCapacity,Nat.one_mul]
  have hProductFixed (r : ℕ) (hr : r=3100 ∨ r=3101 ∨ r=3102 ∨ r=3103) :
      product.indices r=cached.indices r := hiProduct r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
  let leafArgs := prepared k 2 3 (leafAssignments k) product
  have heArgs : execute (rootProgram k) 15 product=some leafArgs :=
    setup_execution k 2 3 (leafAssignments k) (by decide) rfl product hpProduct
  obtain ⟨hLeafL,hLeafK,hLeafD,hLeafWD,hLeafOne,hLeafTwo,hLeafE,hArgM,hArgL,hArgSource,hArgOutput,hArgStride⟩ :=
    leaf_values k {product with pc := 0}
  have hProductM : product.indices 3100=m :=
    (hProductFixed 3100 (Or.inl rfl)).trans (hCacheV.1.trans hM)
  have hProductSource : product.indices 3101=source :=
    (hProductFixed 3101 (Or.inr (Or.inl rfl))).trans (hCacheV.2.1.trans hSource)
  have hProductWeights : product.indices 3102=weightsSource :=
    (hProductFixed 3102 (Or.inr (Or.inr (Or.inl rfl)))).trans (hCacheV.2.2.1.trans hWeights)
  have hProductB : product.indices 3103=B :=
    (hProductFixed 3103 (Or.inr (Or.inr (Or.inr rfl)))).trans (hCacheV.2.2.2.trans hB)
  have hArgFixed : FixedData k m K source weightsSource B leafArgs := by
    refine {
      count := ?_
      points := ?_
      weights := ?_
      productBase := ?_
      leaves := hLeafL.trans hL
      depth := hLeafK.trans hK
      scale := hLeafD
      weightedScale := hLeafWD
      one := hLeafOne
      two := hLeafTwo
      weightedBaseIndex := hLeafE.trans hEnd }
    · exact (setup_index k 2 3 3100 (leafAssignments k) product
        (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans hProductM
    · exact (setup_index k 2 3 3101 (leafAssignments k) product
        (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans hProductSource
    · exact (setup_index k 2 3 3102 (leafAssignments k) product
        (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans hProductWeights
    · exact (setup_index k 2 3 3103 (leafAssignments k) product
        (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans hProductB
  have hEBase : B≤E := weightedBase_ge_productBase k B K
  have hArgsMemory : leafArgs.memory=product.memory := setup_memory k 2 3 (leafAssignments k) product
  obtain ⟨tl,leaves,heLeaves,hpLeaves,htLeaves,hLeafRows,hmLeaves,hiLeaves,hrLeaves⟩ :=
    leaf_execution k m (2^K) weightsSource E ((2*D)*2) points weights (by dsimp only [D];omega)
      (by omega) leafArgs rfl (hArgM.trans hProductM) (hArgL.trans hL)
      (hArgSource.trans hProductWeights) (hArgOutput.trans hEnd) hArgStride
      (by rw [hArgsMemory];exact hWeightsProduct)
  have hLeavesFixed : FixedData k m K source weightsSource B leaves :=
    FixedData.transfer k m K source weightsSource B leafArgs leaves hArgFixed
      (by intro r hr;exact hiLeaves r (by have hh := fixedSlots_high r hr;omega))
  let final := prepared k 4 5 loopAssignments leaves
  have heLoop : execute (rootProgram k) 11 leaves=some final :=
    setup_execution k 4 5 loopAssignments (by decide) rfl leaves hpLeaves
  have hLoop := loop_values {leaves with pc := 0}
  have hFixed : FixedData k m K source weightsSource B final :=
    FixedData.transfer k m K source weightsSource B leaves final hLeavesFixed
      (setup_fixed_frame k 4 5 loopAssignments leaves (Or.inl rfl))
  have hLeafEnd : levelBase E (2*D) K 1=E+2^K*((2*D)*2) := by
    rw [levelBase_succ,levelBase_zero,nodeCount_zero,coefficientCapacity_zero]
  have hFinalNext : final.indices 3120=levelBase E (2*D) K 1 := by
    change (NLANaturalIndexCode.run loopAssignments {leaves with pc := 0}).indices 3120=_
    rw [hLoop.2.2.2.2.2.2.2,hLeavesFixed.weightedBaseIndex,hLeavesFixed.leaves,hLeavesFixed.weightedScale]
    exact hLeafEnd.symm
  have hSetupHigh (b next : ℕ) (a : List NLANaturalIndexCode.Assignment) (old : MachineState)
      (ha : a=cacheAssignments ∨ a=leafAssignments k ∨ a=loopAssignments) :
      ∀ r, 3140≤r → (prepared k b next a old).indices r=old.indices r := by
    intro r hr
    apply setup_index
    rcases ha with rfl|rfl|rfl <;> simp [cacheAssignments,leafAssignments,loopAssignments,NLANaturalIndexCode.destination] <;> omega
  have hInvariant : TreeInvariant s k m K source weightsSource B points weights 0 final := by
    refine {
      fixed := hFixed
      level := hLoop.1
      nodes := hLoop.2.1.trans (hLeavesFixed.leaves.trans (nodeCount_zero K).symm)
      capacity := hLoop.2.2.1
      productCursor := ?_
      weightedCursor := ?_
      productStride := ?_
      weightedStride := ?_
      nextWeightedCursor := hFinalNext
      productCoefficients := ?_
      weightedCoefficients := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · exact hLoop.2.2.2.1.trans (hLeavesFixed.productBase.trans (levelBase_zero B D K).symm)
    · exact hLoop.2.2.2.2.1.trans (hLeavesFixed.weightedBaseIndex.trans (levelBase_zero E (2*D) K).symm)
    · change (NLANaturalIndexCode.run loopAssignments {leaves with pc := 0}).indices 3117=_
      rw [hLoop.2.2.2.2.2.1,hLeavesFixed.scale,coefficientCapacity_zero]
    · change (NLANaturalIndexCode.run loopAssignments {leaves with pc := 0}).indices 3118=_
      rw [hLoop.2.2.2.2.2.2.1,hLeavesFixed.weightedScale,coefficientCapacity_zero]
    · intro a ha i hi c hc
      rw [setup_memory]
      have hPreserve := NLAFFTClientPolynomialProductTreeRootInvariant.previous_level_preserved product.memory leaves.memory
        B D K K a i (by dsimp only [D];omega) ha hi
        (by intro z hz;exact (hmLeaves z (Or.inl hz)).trans (congrFun (setup_memory k 2 3 (leafAssignments k) product) z)) c hc
      exact hPreserve.trans (hRows a ha i hi c hc)
    · intro a ha i hi c hc
      have ha0 : a=0 := by omega
      subst a
      rw [setup_memory]
      simpa only [levelBase_zero,coefficientCapacity_zero] using hLeafRows i hi c hc
    · intro z hz
      rw [setup_memory]
      change z<B ∨ levelBase E (2*D) K 1≤z at hz
      have hLeafOutside : z<E ∨ E+2^K*((2*D)*2)≤z := by rw [←hLeafEnd];omega
      have hProductOutside : z<B ∨ E≤z := by have hh := levelBase_monotone E (2*D) K (show 0≤1 by omega);rw [levelBase_zero] at hh;omega
      exact (hmLeaves z hLeafOutside).trans ((congrFun (setup_memory k 2 3 (leafAssignments k) product) z).trans
        ((hmProduct z hProductOutside).trans (congrFun hCacheMemory z)))
    · intro r hr
      exact (hSetupHigh 4 5 loopAssignments leaves (Or.inr (Or.inr rfl)) r hr).trans
        ((hiLeaves r (by omega)).trans
          ((hSetupHigh 2 3 (leafAssignments k) product (Or.inr (Or.inl rfl)) r hr).trans
            ((hiProduct r (by omega)).trans (hSetupHigh 0 1 cacheAssignments s (Or.inl rfl) r hr))))
    · intro r hr
      exact (congrFun (setup_registers k 4 5 loopAssignments leaves) r).trans
        ((hrLeaves r (by omega)).trans ((congrFun (setup_registers k 2 3 (leafAssignments k) product) r).trans
          ((hrProduct r hr).trans (congrFun (setup_registers k 0 1 cacheAssignments s) r))))
  have hTrace : execute (rootProgram k) (6+tp+15+tl+11) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,heCache,Option.bind_some,heProduct,
      Option.bind_some,heArgs,Option.bind_some,heLeaves,Option.bind_some,heLoop]
  exact ⟨6+tp+15+tl+11,final,hTrace,rfl,by dsimp only [K] at *;omega,hSize,hInvariant⟩

end NLAFFTClientPolynomialWeightedTreePrefix
