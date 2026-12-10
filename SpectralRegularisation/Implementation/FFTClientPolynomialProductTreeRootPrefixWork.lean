module

/- Attributed source port of PolynomialProductTreeRootPrefixWork; original pinned source SHA256 5508be1c5e179f94e9b240520e07c18311aa763f032122390d9b8653f9f29ca7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootSetup NLAFFTClientPolynomialProductTreeRootCalls
  NLAFFTClientPolynomialProductTreeRootInvariant NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

theorem prefix_execution (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hBefore : source+2*m ≤ B) (s : MachineState) (hpc : s.pc = 0)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 5 ∧
      steps ≤ 3*Nat.clog 2 m+27*(2^Nat.clog 2 m)+42 ∧ m ≤ 2^Nat.clog 2 m ∧
      TreeInvariant s k m (Nat.clog 2 m) source B points 0 final := by
  let K := Nat.clog 2 m
  let D := 67*k+4
  let cached := prepared k 0 1 cacheAssignments s
  have hCache : execute (rootProgram k) 6 s = some cached :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  have hCacheV := cache_values {s with pc := 0}
  have hCacheM : cached.indices 2200 = m := hCacheV.1.trans hM
  have hCacheSource : cached.indices 2210 = source := hCacheV.2.1.trans hSource
  have hCacheB : cached.indices 2211 = B := hCacheV.2.2.1.trans hB
  have hTarget : cached.indices 1004 = m := hCacheV.2.2.2.trans hM
  obtain ⟨capacity,heCapacity,hpcCapacity,hL,hK,hSize,hUpper,hCapMemory,hCapRegisters,hCapIndices⟩ :=
    capacity_execution k m cached rfl hTarget
  have hCapHigh (r : ℕ) (hr : 2200 ≤ r) : capacity.indices r = cached.indices r :=
    hCapIndices r (by simp;omega)
  let leafArgs := prepared k 2 3 (leafAssignments k) capacity
  have heLeafArgs : execute (rootProgram k) 13 capacity = some leafArgs :=
    setup_execution k 2 3 (leafAssignments k) (by decide) rfl capacity hpcCapacity
  obtain ⟨hLeafL,hLeafK,hLeafD,hLeafOne,hLeafTwo,hLeafStride,hLeafM,hLeafCount,hLeafSource,hLeafB,hLeafArgStride⟩ :=
    leaf_values k {capacity with pc := 0}
  have hArgCount : leafArgs.indices 2048 = m := hLeafM.trans ((hCapHigh 2200 (by decide)).trans hCacheM)
  have hArgL : leafArgs.indices 2049 = 2^K := hLeafCount.trans hL
  have hArgSource : leafArgs.indices 2050 = source := hLeafSource.trans ((hCapHigh 2210 (by decide)).trans hCacheSource)
  have hArgB : leafArgs.indices 2051 = B := hLeafB.trans ((hCapHigh 2211 (by decide)).trans hCacheB)
  have hArgsMemory : leafArgs.memory = s.memory :=
    (setup_memory k 2 3 (leafAssignments k) capacity).trans (hCapMemory.trans (setup_memory k 0 1 cacheAssignments s))
  have hArgFixed : FixedData k m K source B leafArgs := by
    refine {
      count := ?_
      leaves := hLeafL.trans hL
      depth := hLeafK.trans hK
      pointBase := ?_
      treeBase := ?_
      scale := hLeafD
      one := hLeafOne
      two := hLeafTwo }
    · exact (setup_index k 2 3 2200 (leafAssignments k) capacity (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans
        ((hCapHigh 2200 (by decide)).trans hCacheM)
    · exact (setup_index k 2 3 2210 (leafAssignments k) capacity (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans
        ((hCapHigh 2210 (by decide)).trans hCacheSource)
    · exact (setup_index k 2 3 2211 (leafAssignments k) capacity (by simp [leafAssignments,NLANaturalIndexCode.destination])).trans
        ((hCapHigh 2211 (by decide)).trans hCacheB)
  obtain ⟨t,leaves,heLeaf,hpcLeaves,htLeaf,hRows,hLeafMemory,hLeafIndices,hLeafRegisters⟩ :=
    leaf_execution k m (2^K) source B (2*D) points (by dsimp only [D];omega) hBefore leafArgs rfl
      hArgCount hArgL hArgSource hArgB hLeafArgStride (by simpa only [hArgsMemory] using hWords)
  have hLeavesFixed : FixedData k m K source B leaves :=
    FixedData.transfer k m K source B leafArgs leaves hArgFixed
      (fun r hr => hLeafIndices r (by have hh := fixedSlots_high r hr;omega))
  have hLeavesStride : leaves.indices 2207 = 2*D := (hLeafIndices 2207 (by decide)).trans hLeafStride
  let final := prepared k 4 5 loopAssignments leaves
  have heLoopArgs : execute (rootProgram k) 8 leaves = some final :=
    setup_execution k 4 5 loopAssignments (by decide) rfl leaves hpcLeaves
  have hLoopV := loop_values {leaves with pc := 0}
  have hFixed : FixedData k m K source B final :=
    FixedData.transfer k m K source B leaves final hLeavesFixed
      (setup_fixed_frame k 4 5 loopAssignments leaves (Or.inl rfl))
  have hFinalStride : final.indices 2207 = D*coefficientCapacity 0 := by
    have hh := setup_index k 4 5 2207 loopAssignments leaves (by simp [loopAssignments,NLANaturalIndexCode.destination])
    rw [hh,hLeavesStride,coefficientCapacity_zero]
    ring
  have hFinalSource : final.indices 2206 = levelBase B D K 0 := by
    exact hLoopV.2.2.2.1.trans (hLeavesFixed.treeBase.trans (levelBase_zero B D K).symm)
  have hFinalNext : final.indices 2208 = levelBase B D K 1 := by
    change (NLANaturalIndexCode.run loopAssignments {leaves with pc := 0}).indices 2208 = _
    rw [hLoopV.2.2.2.2,hLeavesFixed.treeBase,hLeavesFixed.leaves,hLeavesStride]
    rw [levelBase_succ,levelBase_zero,nodeCount_zero,coefficientCapacity_zero]
    ring
  have hTreeEnd : levelBase B D K 1 = B+2^K*(2*D) := by
    rw [levelBase_succ,levelBase_zero,nodeCount_zero,coefficientCapacity_zero]
    ring
  have hInvariant : TreeInvariant s k m K source B points 0 final := by
    refine {
      fixed := hFixed
      level := hLoopV.1
      nodes := ?_
      capacity := hLoopV.2.2.1
      sourceCursor := hFinalSource
      stride := hFinalStride
      nextCursor := hFinalNext
      coefficients := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · exact hLoopV.2.1.trans (hLeavesFixed.leaves.trans (nodeCount_zero K).symm)
    · intro a ha i hi c hc
      have ha0 : a = 0 := by omega
      subst a
      rw [setup_memory]
      change readComplex leaves.memory (B+i*(D*2)) c = _
      simpa only [nodePolynomial_zero,Nat.mul_comm D 2] using
        hRows i hi c hc
    · intro x hx
      rw [setup_memory]
      change x < B ∨ levelBase B D K 1 ≤ x at hx
      rw [hTreeEnd] at hx
      exact (hLeafMemory x hx).trans (congrFun hArgsMemory x)
    · intro r hr
      exact (setup_high_frame k 4 5 r loopAssignments leaves hr (Or.inr (Or.inr (Or.inl rfl)))).trans
        ((hLeafIndices r (by omega)).trans
          ((setup_high_frame k 2 3 r (leafAssignments k) capacity hr (Or.inr (Or.inl rfl))).trans
            ((hCapHigh r (by omega)).trans (setup_high_frame k 0 1 r cacheAssignments s hr (Or.inl rfl)))))
    · intro r hr
      exact (congrFun (setup_registers k 4 5 loopAssignments leaves) r).trans
        ((hLeafRegisters r (by omega)).trans
          ((congrFun (setup_registers k 2 3 (leafAssignments k) capacity) r).trans
            ((congrFun hCapRegisters r).trans (congrFun (setup_registers k 0 1 cacheAssignments s) r))))
  have hTrace : execute (rootProgram k) (6+(3*K+6)+13+t+8) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,hCache,Option.bind_some,heCapacity,
      Option.bind_some,heLeafArgs,Option.bind_some,heLeaf,Option.bind_some,heLoopArgs]
  exact ⟨6+(3*K+6)+13+t+8,final,hTrace,rfl,by dsimp only [K] at *;omega,
    by simpa only [hL] using hSize,hInvariant⟩

end NLAFFTClientPolynomialProductTreeRootPrefix
