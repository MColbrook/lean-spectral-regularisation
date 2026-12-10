module

/- Attributed source port of PolynomialMultipointPrefixWork; original pinned source SHA256 e22617fe396baa35a628f5e4f3e4f814bbe590f94d05f78335916b8023265ed9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointTreePrefixWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointSetup NLAFFTClientPolynomialMultipointCalls NLAFFTClientPolynomialMultipointLayout
  NLAFFTClientPolynomialMultipointInvariant NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
  NLAPolynomialRemainderTreeAlgebra NLAFFTClientPolynomialMultipointTreePrefix

theorem prefix_execution (k N m psrc source B : ℕ) (hk : 32 ≤ k) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hp : p.degree < (N : WithBot ℕ)) (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 0 = N) (hM : s.indices 1 = m)
    (hP : s.indices 15 = psrc) (hSource : s.indices 16 = source) (hB : s.indices 17 = B)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 5 ∧
      steps ≤ NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
        NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k (globalSize N (2^Nat.clog 2 m))+
        19*(2^Nat.clog 2 m)+97 ∧ m ≤ 2^Nat.clog 2 m ∧
      MultipointInvariant s k N m (Nat.clog 2 m) B p points 0 final := by
  let K := Nat.clog 2 m
  let L := 2^K
  let D := 67*k+4
  let E := treeEnd B D K
  let W := workspace E L K
  let G := workspaceEnd k W N L
  let root := nodePolynomial m points K 0
  obtain ⟨tp,args,hePrefix,hpcArgs,htPrefix,hSize,hFixed,hArgN,hArgUq,hArgP,hArgQ,hArgW,hArgC,hArgOutput,
      hTree,hMemory,hIndices,hRegisters⟩ :=
    tree_prefix_execution k N m psrc source B hk points hPBefore hBefore s hpc hN hM hP hSource hB hWords
  change ∀ x, x < B ∨ E ≤ x → args.memory x = s.memory x at hMemory
  have hBE : B ≤ E := by dsimp only [E,treeEnd,levelBase];omega
  have hEW : E+2*L ≤ W := by
    have hMul := Nat.mul_le_mul_right (2*L) (show 1 ≤ K+1 by omega)
    dsimp only [W,workspace,remainderBase]
    omega
  have hWG : W ≤ G := by dsimp only [G,workspaceEnd];omega
  have hRootBound : root.degree ≤ (L : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans (by exact_mod_cast nodePolynomial_natDegree m points K 0)
  have hRootSupport : root.degree < ((L+1 : ℕ) : WithBot ℕ) := nodePolynomial_degree m points K 0
  have hQBefore : levelBase B D K K+2*(L+1) ≤ W := by
    have hRow := NLAFFTClientPolynomialProductTreeRootInvariant.row_end B D K K 0 (by dsimp only [D];omega)
      (by simp [nodeCount_last])
    change levelBase B D K K+0*(D*coefficientCapacity K)+2*coefficientCapacity K ≤ E at hRow
    simp only [Nat.zero_mul,Nat.add_zero,coefficientCapacity] at hRow
    omega
  have hPWordsArgs : ∀ i < N, readComplex args.memory psrc i = p.coeff i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory args.memory psrc N B
      (fun x hx => hMemory x (Or.inl hx)) hPBefore i hi).trans (hPWords i hi)
  have hQWordsArgs : ∀ i < L+1, readComplex args.memory (levelBase B D K K) i = root.coeff i := by
    intro i hi
    simpa only [Nat.zero_mul,Nat.add_zero] using
      hTree K le_rfl 0 (by change 0 < nodeCount K K;simp [nodeCount_last]) i hi
  obtain ⟨tn,node,heNode,hpcNode,htNode,hRemainder,hNodeMemory,hNodeIndices,hNodeRegisters⟩ :=
    node_execution k N (L+1) psrc (levelBase B D K K) W L E hk (by omega) hQBefore hEW
      p root (nodePolynomial_monic m points K 0) hp hRootSupport hRootBound args hpcArgs
      hArgN hArgUq hArgP hArgQ hArgW hArgC hArgOutput hPWordsArgs hQWordsArgs
  have hDegree : root.natDegree+1 ≤ L+1 := by
    have h := nodePolynomial_natDegree m points K 0
    change root.natDegree ≤ L at h
    omega
  have hWorkEnd : NLAFFTClientPolynomialRemainderNodeCalls.workspaceEnd k N W root.natDegree ≤ G :=
    NLAFFTClientPolynomialRemainderNodeBounds.workspaceEnd_le k N W root.natDegree (L+1) (globalSize N L)
      (by unfold globalSize;omega) (by unfold globalSize;omega) hDegree
  have htUniform := NLAFFTClientPolynomialRemainderUniformClock.divisionClock_le_uniform k N (L+1) root.natDegree
    (globalSize N L) hk (by unfold globalSize;omega) (by unfold globalSize;omega) hDegree
  have hNodeFixed : FixedData k K B node := FixedData.transfer k K B args node hFixed
    (fun r hr => hNodeIndices r (by have hh := fixedSlots_high r hr;omega))
  let final := prepared k 4 5 loopAssignments node
  have heLoop : execute (rootProgram k) 11 node = some final :=
    setup_execution k 4 5 loopAssignments (by decide) rfl node hpcNode
  obtain ⟨hvCounter,hvLimit,hvOne,hvWidth,hvCount,hvTree,hvRem,hvNext,hvTwo⟩ := loop_values {node with pc := 0}
  have hFinalMemory : final.memory = node.memory := setup_memory k 4 5 loopAssignments node
  have hFinalFixed : FixedData k K B final := FixedData.transfer k K B node final hNodeFixed
    (setup_fixed_frame k 4 5 loopAssignments node (Or.inl rfl))
  have hInv : MultipointInvariant s k N m K B p points 0 final := by
    refine {
      fixed := hFinalFixed
      counter := hvCounter
      limit := hvLimit.trans hNodeFixed.depth
      one := hvOne
      currentWidth := hvWidth.trans (by simpa only [width_zero] using hNodeFixed.leaves)
      nodes := hvCount.trans (by decide)
      treeCursor := hvTree.trans (by simpa only [Nat.sub_zero] using hNodeFixed.rootPointer)
      remainderCursor := hvRem.trans (by simpa only [remainderBase_zero] using hNodeFixed.remainder)
      nextCursor := ?_
      two := hvTwo
      tree := ?_
      remainders := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · change final.indices 2637 = remainderBase E L 1
      change final.indices 2637 = node.indices 2609+node.indices 2614 at hvNext
      rw [hvNext,hNodeFixed.remainder,hNodeFixed.rowWords]
      simp [remainderBase,E,L,D]
    · intro h hh i hi c hc
      rw [hFinalMemory]
      exact (tree_before_remainders args.memory node.memory B D K h i (by dsimp only [D];omega) hh hi
        (fun x hx => hNodeMemory x (Or.inl hx) (Or.inl (by omega))) c hc).trans (hTree h hh i hi c hc)
    · intro i hi c hc
      have hi0 : i = 0 := by change i < 1 at hi;omega
      subst i
      simpa only [hFinalMemory,remainderBase_zero,width_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,nodeRemainder] using
        hRemainder c hc
    · intro x hx
      change x < B ∨ G ≤ x at hx
      rw [hFinalMemory]
      have hOut : x < E ∨ E+2*L ≤ x := by rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
      have hWork : x < W ∨ NLAFFTClientPolynomialRemainderNodeCalls.workspaceEnd k N W root.natDegree ≤ x := by
        rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
      exact (hNodeMemory x hOut hWork).trans (hMemory x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))
    · intro r hr
      exact (setup_high_frame k 4 5 r loopAssignments node hr (Or.inr (Or.inr (Or.inl rfl)))).trans
        ((hNodeIndices r (by omega)).trans (hIndices r hr))
    · intro r hr
      exact (congrFun (setup_registers k 4 5 loopAssignments node) r).trans
        ((hNodeRegisters r hr).trans (hRegisters r hr))
  have hTrace : execute (rootProgram k) (tp+tn+11) s = some final := by
    rw [execute_add,execute_add,hePrefix,Option.bind_some,heNode,Option.bind_some,heLoop]
  exact ⟨tp+tn+11,final,hTrace,rfl,by dsimp only [K,L] at *;omega,hSize,hInv⟩

end NLAFFTClientPolynomialMultipointPrefix
