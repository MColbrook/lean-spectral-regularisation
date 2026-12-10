module

/- Attributed source port of PolynomialMultipointBodyWork; original pinned source SHA256 bb836e3c0d559937763a173bfce1eed99946941ee18235f76cf391b42b777a4a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointClockWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointBody
set_option maxHeartbeats 2000000
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointSetup NLAFFTClientPolynomialMultipointCalls NLAFFTClientPolynomialMultipointLayout
  NLAFFTClientPolynomialMultipointInvariant NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
  NLAPolynomialRemainderTreeAlgebra

theorem body_execution (initial s : MachineState) (k N m K B a : ℕ) (hk : 32 ≤ k)
    (p : Polynomial ℂ) (points : ℕ → ℂ) (hInv : MultipointInvariant initial k N m K B p points a s)
    (ha : a < K) :
    ∃ steps final, execute (rootProgram k) steps {s with pc := address k 6} = some final ∧
      steps ≤ bodyClock k K a ∧
      (rootProgram k)[final.pc]? = some (.indexAdd 2630 2630 2632 (address k 5)) ∧
      final.indices 2630 = a ∧ final.indices 2631 = K ∧ final.indices 2632 = 1 ∧
      MultipointInvariant initial k N m K B p points (a+1)
        (countedLoopBump final 2630 2632 (address k 5)) := by
  let H := K-(a+1)
  let R := width K (a+1)
  let M := 2^a
  let D := 67*k+4
  let E := treeEnd B D K
  let W := workspace E (2^K) K
  let G := workspaceEnd k W N (2^K)
  let output := remainderBase E (2^K) (a+1)
  let qbase := levelBase B D K H
  have hHeight : K-a = H+1 := by omega
  have hR : R = 2^H := rfl
  have hWidth : width K a = 2*R := width_succ K a ha
  have hD : 2 ≤ D := by dsimp only [D];omega
  have hBE : B ≤ E := by dsimp only [E,treeEnd,levelBase];omega
  have hEW : E ≤ W := by dsimp only [W,workspace,remainderBase];omega
  have hWG : W ≤ G := by dsimp only [G,workspaceEnd];omega
  have hEOutput : E ≤ output := by dsimp only [output,remainderBase];omega
  let halfArgs := prepared k 6 7 halfAssignments {s with pc := address k 6}
  have heHalf : execute (rootProgram k) 3 {s with pc := address k 6} = some halfArgs :=
    setup_execution k 6 7 halfAssignments (by decide) rfl _ rfl
  have hHalfCount : halfArgs.indices 64 = 2*R :=
    (half_values {s with pc := 0}).trans (hInv.currentWidth.trans hWidth)
  obtain ⟨quotient,heQuotient,hpcQuotient,hChild,hQuotientMemory,hQuotientRegisters,hQuotientIndices⟩ :=
    quotient_execution k R halfArgs rfl hHalfCount
  have hQuotientHigh (r : ℕ) (hr : 2600 ≤ r) : quotient.indices r = s.indices r :=
    (hQuotientIndices r (by omega) (by omega) (by omega) (by omega)).trans
      (setup_index k 6 7 r halfAssignments _ (by simp [halfAssignments,NLANaturalIndexCode.destination];omega))
  let args := prepared k 8 9 levelAssignments quotient
  have heArgs : execute (rootProgram k) 15 quotient = some args :=
    setup_execution k 8 9 levelAssignments (by decide) rfl quotient hpcQuotient
  obtain ⟨hvR,hvCount,hvStride,hvQ,hvM,hvArgR,hvP,hvArgQ,hvOutput,hvW,hvArgStride⟩ :=
    level_values {quotient with pc := 0}
  have hArgsStable (r : ℕ) (hr : 2600 ≤ r) (hUpper : r < 2640) : args.indices r = s.indices r :=
    (setup_index k 8 9 r levelAssignments quotient
      (by simp [levelAssignments,NLANaturalIndexCode.destination];omega)).trans (hQuotientHigh r hr)
  have hArgsMemory : args.memory = s.memory :=
    (setup_memory k 8 9 levelAssignments quotient).trans
      (hQuotientMemory.trans (setup_memory k 6 7 halfAssignments _))
  have hArgM : args.indices 2480 = M := hvM.trans ((hQuotientHigh 2634 (by decide)).trans hInv.nodes)
  have hArgR : args.indices 2481 = 2^H := hvArgR.trans (hChild.trans hR)
  have hArgP : args.indices 2482 = remainderBase E (2^K) a :=
    hvP.trans ((hQuotientHigh 2636 (by decide)).trans hInv.remainderCursor)
  have hArgOutput : args.indices 2484 = output :=
    hvOutput.trans ((hQuotientHigh 2637 (by decide)).trans hInv.nextCursor)
  have hArgW : args.indices 2485 = W := hvW.trans ((hQuotientHigh 2616 (by decide)).trans hInv.fixed.workspace)
  have hArgStride : args.indices 2486 = D*(R+1) := by
    change args.indices 2486 = quotient.indices 2608*(quotient.indices 66+quotient.indices 2632) at hvArgStride
    rw [hvArgStride,hQuotientHigh 2608 (by decide),hInv.fixed.scale,hChild,
      hQuotientHigh 2632 (by decide),hInv.one]
  have hArgQ : args.indices 2483 = qbase := by
    change args.indices 2483 = quotient.indices 2635-
      (quotient.indices 2634*quotient.indices 2638)*(quotient.indices 2608*(quotient.indices 66+quotient.indices 2632)) at hvArgQ
    rw [hvArgQ,hQuotientHigh 2635 (by decide),hInv.treeCursor,hQuotientHigh 2634 (by decide),hInv.nodes,
      hQuotientHigh 2638 (by decide),hInv.two,hQuotientHigh 2608 (by decide),hInv.fixed.scale,hChild,
      hQuotientHigh 2632 (by decide),hInv.one]
    simpa only [Nat.mul_comm (2^a) 2] using child_tree_base B D K a ha
  have hPBefore : remainderBase E (2^K) a+M*(4*(2^H)) ≤ output := by
    exact le_of_eq (parent_remainder_end E K a ha)
  have hQBefore : qbase+2*M*(D*(2^H+1)) ≤ output := by
    have hEnd := child_tree_end B D K a ha
    have hTreeEnd := tree_level_before_end B D K a
    change qbase+(2*M)*(D*(2^H+1)) = levelBase B D K (K-a) at hEnd
    change qbase+2*M*(D*(2^H+1)) ≤ output
    omega
  have hOutputBefore : output+M*(4*(2^H)) ≤ W := output_remainder_end E K a ha
  have hPWords : ∀ i < M, ∀ c < 2*(2^H),
      readComplex args.memory (remainderBase E (2^K) a+i*(4*(2^H))) c =
        (nodeRemainder p m points (H+1) i).coeff c := by
    intro i hi c hc
    have h := hInv.remainders i hi c (by rw [hWidth];exact hc)
    rw [hHeight,hWidth,hR] at h
    rw [hArgsMemory]
    have hScale : 2*(2*(2^H)) = 4*(2^H) := by ring
    rw [hScale] at h
    exact h
  have hQWords : ∀ i < 2*M, ∀ c < 2^H+1,
      readComplex args.memory (qbase+i*(D*(2^H+1))) c = (nodePolynomial m points H i).coeff c := by
    intro i hi c hc
    rw [hArgsMemory]
    exact hInv.tree H (by omega) i (by change i < nodeCount K (K-(a+1));rw [child_count K a ha];exact hi) c hc
  obtain ⟨tl,level,heLevel,hpcLevel,htLevel,hRows,hLevelMemory,hLevelIndices,hLevelRegisters⟩ :=
    level_execution k m H M (remainderBase E (2^K) a) qbase output (D*(R+1)) W hk p points
      (by exact Nat.mul_le_mul_right (R+1) hD) hPBefore hQBefore hOutputBefore args rfl
      hArgM hArgR hArgP hArgQ hArgOutput hArgW hArgStride hPWords hQWords
  have hLevelStable (r : ℕ) (hr : 2600 ≤ r) (hUpper : r < 2640) : level.indices r = s.indices r :=
    (hLevelIndices r (by omega)).trans (hArgsStable r hr hUpper)
  have hChildTemp : level.indices 2640 = R := (hLevelIndices 2640 (by decide)).trans (hvR.trans hChild)
  have hCountTemp : level.indices 2641 = 2*M := by
    change args.indices 2641 = quotient.indices 2634*quotient.indices 2638 at hvCount
    rw [hLevelIndices 2641 (by decide),hvCount,hQuotientHigh 2634 (by decide),hInv.nodes,
      hQuotientHigh 2638 (by decide),hInv.two]
    ring
  have hQTemp : level.indices 2645 = qbase := by
    have hSame : args.indices 2645 = args.indices 2483 := hvQ.trans hvArgQ.symm
    exact (hLevelIndices 2645 (by decide)).trans (hSame.trans hArgQ)
  let final := prepared k 10 11 advanceAssignments level
  have heAdvance : execute (rootProgram k) 7 level = some final :=
    setup_execution k 10 11 advanceAssignments (by decide) rfl level hpcLevel
  obtain ⟨hvWidth,hvNodes,hvTree,hvRem,hvNext⟩ := advance_values {level with pc := 0}
  have hFinalMemory : final.memory = level.memory := setup_memory k 10 11 advanceAssignments level
  have hFinalCounter : final.indices 2630 = a :=
    (setup_index k 10 11 2630 advanceAssignments level (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
      ((hLevelStable 2630 (by decide) (by decide)).trans hInv.counter)
  have hFinalLimit : final.indices 2631 = K :=
    (setup_index k 10 11 2631 advanceAssignments level (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
      ((hLevelStable 2631 (by decide) (by decide)).trans hInv.limit)
  have hFinalOne : final.indices 2632 = 1 :=
    (setup_index k 10 11 2632 advanceAssignments level (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
      ((hLevelStable 2632 (by decide) (by decide)).trans hInv.one)
  have hWorkEnd : NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^H) W ≤ G := child_workspace_le k N K a W ha
  have hFinalInvZero : MultipointInvariant initial k N m K B p points (a+1)
      (countedLoopBump {final with pc := 0} 2630 2632 0) := by
    refine {
      fixed := ?_
      counter := by simp [countedLoopBump,hFinalCounter,hFinalOne]
      limit := hFinalLimit
      one := hFinalOne
      currentWidth := hvWidth.trans hChildTemp
      nodes := by exact (hvNodes.trans hCountTemp).trans (by dsimp only [M];rw [pow_succ];ring)
      treeCursor := hvTree.trans hQTemp
      remainderCursor := hvRem.trans ((hLevelStable 2637 (by decide) (by decide)).trans hInv.nextCursor)
      nextCursor := ?_
      two := ?_
      tree := ?_
      remainders := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · apply FixedData.transfer k K B s _ hInv.fixed
      intro r hr
      have hLow := fixedSlots_high r hr
      have hUpper : r < 2640 := by simp [fixedSlots] at hr;omega
      have hSetup := setup_fixed_frame k 10 11 advanceAssignments level (Or.inr (Or.inr (Or.inr rfl))) r hr
      have hBump : (countedLoopBump {final with pc := 0} 2630 2632 0).indices r = final.indices r := by
        simp [countedLoopBump,Function.update_of_ne (by simp [fixedSlots] at hr;omega : r ≠ 2630)]
      exact hBump.trans (hSetup.trans (hLevelStable r (by omega) hUpper))
    · change final.indices 2637 = remainderBase E (2^K) (a+1+1)
      change final.indices 2637 = level.indices 2637+level.indices 2614 at hvNext
      rw [hvNext,hLevelStable 2637 (by decide) (by decide),hInv.nextCursor,
        hLevelStable 2614 (by decide) (by decide),hInv.fixed.rowWords,remainderBase_succ]
      simp [remainderBase,E,D]
      ring
    · change final.indices 2638 = 2
      exact (setup_index k 10 11 2638 advanceAssignments level (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
        ((hLevelStable 2638 (by decide) (by decide)).trans hInv.two)
    · intro h hh i hi c hc
      change readComplex final.memory _ c = _
      rw [hFinalMemory]
      exact (tree_before_remainders s.memory level.memory B D K h i hD hh hi
        (fun x hx => (hLevelMemory x (Or.inl (by omega)) (Or.inl (by omega))).trans (congrFun hArgsMemory x)) c hc).trans
          (hInv.tree h hh i hi c hc)
    · intro i hi c hc
      change readComplex final.memory _ c = _
      rw [hFinalMemory]
      have h := hRows i (by simpa only [pow_succ,Nat.mul_comm] using hi) c hc
      exact h
    · intro x hx
      change x < B ∨ G ≤ x at hx
      change final.memory x = initial.memory x
      rw [hFinalMemory]
      have hOut : x < output ∨ output+M*(4*(2^H)) ≤ x := by
        rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
      have hWork : x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^H) W ≤ x := by
        rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
      exact (hLevelMemory x hOut hWork).trans ((congrFun hArgsMemory x).trans (hInv.memory x hx))
    · intro r hr
      have hBump : (countedLoopBump {final with pc := 0} 2630 2632 0).indices r = final.indices r := by
        simp [countedLoopBump,Function.update_of_ne (by omega : r ≠ 2630)]
      exact hBump.trans ((setup_high_frame k 10 11 r advanceAssignments level hr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans
        ((hLevelIndices r (by omega)).trans
          ((setup_high_frame k 8 9 r levelAssignments quotient hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            ((hQuotientIndices r (by omega) (by omega) (by omega) (by omega)).trans
              ((setup_high_frame k 6 7 r halfAssignments _ hr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans (hInv.indices r hr))))))
    · intro r hr
      exact (congrFun (setup_registers k 10 11 advanceAssignments level) r).trans
        ((hLevelRegisters r hr).trans
          ((congrFun (setup_registers k 8 9 levelAssignments quotient) r).trans
            ((congrFun hQuotientRegisters r).trans
              ((congrFun (setup_registers k 6 7 halfAssignments _) r).trans (hInv.registers r hr)))))
  have hFinalInv : MultipointInvariant initial k N m K B p points (a+1)
      (countedLoopBump final 2630 2632 (address k 5)) :=
    invariant_at_pc initial (countedLoopBump {final with pc := 0} 2630 2632 0) k N m K B (a+1)
      (address k 5) p points hFinalInvZero
  have h1 := NLAScalarTrialSelector.execute_trans (rootProgram k) 3 (3*R+6)
    {s with pc := address k 6} halfArgs quotient heHalf heQuotient
  have h2 := NLAScalarTrialSelector.execute_trans (rootProgram k) (3+(3*R+6)) 15
    {s with pc := address k 6} quotient args h1 heArgs
  have h3 := NLAScalarTrialSelector.execute_trans (rootProgram k) (3+(3*R+6)+15) tl
    {s with pc := address k 6} args level h2 heLevel
  have hTrace := NLAScalarTrialSelector.execute_trans (rootProgram k) (3+(3*R+6)+15+tl) 7
    {s with pc := address k 6} level final h3 heAdvance
  change tl ≤ M*(NLAFFTClientPolynomialRemainderPairTree.pairClock k R+13)+16 at htLevel
  exact ⟨3+(3*R+6)+15+tl+7,final,hTrace,by change _ ≤ 3*R+M*(NLAFFTClientPolynomialRemainderPairTree.pairClock k R+13)+47;omega,
    increment_fetch k,hFinalCounter,hFinalLimit,hFinalOne,hFinalInv⟩

end NLAFFTClientPolynomialMultipointBody
