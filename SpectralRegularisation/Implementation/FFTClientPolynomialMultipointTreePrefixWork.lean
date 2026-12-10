module

/- Attributed source port of PolynomialMultipointTreePrefixWork; original pinned source SHA256 e7c6d9da7e869eb6eeae314ce743757cf1d959f9a4c2ceebf4b395ba0fc2c35c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointTreePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointSetup NLAFFTClientPolynomialMultipointCalls NLAFFTClientPolynomialMultipointLayout
  NLAFFTClientPolynomialMultipointInvariant NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

theorem tree_prefix_execution (k N m psrc source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 0 = N) (hM : s.indices 1 = m) (hP : s.indices 15 = psrc)
    (hSource : s.indices 16 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 3 ∧
      steps ≤ NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+36 ∧
      m ≤ 2^Nat.clog 2 m ∧ FixedData k (Nat.clog 2 m) B final ∧
      final.indices 2300 = N ∧ final.indices 2301 = 2^Nat.clog 2 m+1 ∧
      final.indices 2302 = psrc ∧
      final.indices 2303 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      final.indices 2304 = workspace (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m) ∧
      final.indices 2305 = 2^Nat.clog 2 m ∧ final.indices 2306 = treeEnd B (67*k+4) (Nat.clog 2 m) ∧
      (∀ h ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) h, ∀ c < coefficientCapacity h,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) h+i*((67*k+4)*coefficientCapacity h)) c =
          (nodePolynomial m points h i).coeff c) ∧
      (∀ x, x < B ∨ treeEnd B (67*k+4) (Nat.clog 2 m) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2700 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let K := Nat.clog 2 m
  let D := 67*k+4
  let E := treeEnd B D K
  let W := workspace E (2^K) K
  let cached := prepared k 0 1 cacheAssignments s
  have heCache : execute (rootProgram k) 9 s = some cached :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  obtain ⟨hcN,hcM,hcP,hcSource,hcB,hcArgM,hcArgSource⟩ := cache_values {s with pc := 0}
  have hCachedB : cached.indices 17 = B :=
    (setup_index k 0 1 17 cacheAssignments s (by simp [cacheAssignments,NLANaturalIndexCode.destination])).trans hB
  have hCacheMemory : cached.memory = s.memory := setup_memory k 0 1 cacheAssignments s
  obtain ⟨tt,tree,heTree,hpcTree,htTree,hSize,hL,hK,hCap,hRoot,hRows,hTreeMemory,hTreeIndices,hTreeRegisters⟩ :=
    tree_execution k m source B hk points hBefore cached rfl (hcArgM.trans hM) (hcArgSource.trans hSource)
      hCachedB (by simpa only [hCacheMemory] using hWords)
  have hTreeHigh (r : ℕ) (hr : 2600 ≤ r) : tree.indices r = cached.indices r := hTreeIndices r (by omega)
  let final := prepared k 2 3 (allocationAssignments k) tree
  have heAllocate : execute (rootProgram k) 26 tree = some final :=
    setup_execution k 2 3 (allocationAssignments k) (by decide) rfl tree hpcTree
  obtain ⟨haL,haK,haRoot,haD,haE,haWords,haW,haSize,haEnd,haN,haCap,haP,haQ,haArgW,haC,haOutput⟩ :=
    allocation_values k {tree with pc := 0}
  change final.indices 2609 = tree.indices 2206+tree.indices 2205*(67*k+4) at haE
  change final.indices 2614 = 2*tree.indices 2201 at haWords
  change final.indices 2616 = tree.indices 2206+tree.indices 2205*(67*k+4)+
    (tree.indices 2202+1)*(2*tree.indices 2201) at haW
  change final.indices 2306 = tree.indices 2206+tree.indices 2205*(67*k+4) at haOutput
  change final.indices 2304 = tree.indices 2206+tree.indices 2205*(67*k+4)+
    (tree.indices 2202+1)*(2*tree.indices 2201) at haArgW
  have hFinalMemory : final.memory = tree.memory := setup_memory k 2 3 (allocationAssignments k) tree
  have hAllocatedE : final.indices 2609 = E := by
    change final.indices 2609 = treeEnd B D K
    rw [haE,hRoot,hCap,treeEnd_from_root]
    ring
  have hAllocatedW : final.indices 2616 = W := by
    change final.indices 2616 = workspace E (2^K) K
    rw [haW,hRoot,hCap,hK,hL]
    unfold workspace remainderBase
    dsimp only [E,K,D]
    rw [treeEnd_from_root]
    ring
  have hFixed : FixedData k K B final :=
    ⟨haL.trans hL,haK.trans hK,haRoot.trans hRoot,haD,hAllocatedE,by rw [haWords,hL],hAllocatedW⟩
  have hNFinal : final.indices 2300 = N := haN.trans ((hTreeHigh 2600 (by decide)).trans (hcN.trans hN))
  have hPFinal : final.indices 2302 = psrc := haP.trans ((hTreeHigh 2602 (by decide)).trans (hcP.trans hP))
  have hOutputFinal : final.indices 2306 = E := by
    change final.indices 2306 = treeEnd B D K
    rw [haOutput,hRoot,hCap,treeEnd_from_root]
    ring
  have hWFinal : final.indices 2304 = W := by
    change final.indices 2304 = workspace E (2^K) K
    rw [haArgW,hRoot,hCap,hK,hL]
    unfold workspace remainderBase
    dsimp only [E,K,D]
    rw [treeEnd_from_root]
    ring
  have hTrace : execute (rootProgram k) (9+tt+26) s = some final := by
    rw [execute_add,execute_add,heCache,Option.bind_some,heTree,Option.bind_some,heAllocate]
  refine ⟨9+tt+26,final,hTrace,rfl,by omega,hSize,hFixed,hNFinal,haCap.trans hCap,hPFinal,
    haQ.trans hRoot,hWFinal,haC.trans hL,hOutputFinal,?_,?_,?_,?_⟩
  · simpa only [hFinalMemory] using hRows
  · intro x hx
    exact (congrFun (setup_memory k 2 3 (allocationAssignments k) tree) x).trans
      ((hTreeMemory x hx).trans (congrFun hCacheMemory x))
  · intro r hr
    exact (setup_high_frame k 2 3 r (allocationAssignments k) tree hr (Or.inr (Or.inl rfl))).trans
      ((hTreeIndices r (by omega)).trans (setup_high_frame k 0 1 r cacheAssignments s hr (Or.inl rfl)))
  · intro r hr
    exact (congrFun (setup_registers k 2 3 (allocationAssignments k) tree) r).trans
      ((hTreeRegisters r hr).trans (congrFun (setup_registers k 0 1 cacheAssignments s) r))

end NLAFFTClientPolynomialMultipointTreePrefix
