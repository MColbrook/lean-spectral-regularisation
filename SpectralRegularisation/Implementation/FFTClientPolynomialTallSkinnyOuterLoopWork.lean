module

/- Attributed source port of PolynomialTallSkinnyOuterLoopWork; original pinned source SHA256 254bc9f4b9dbf6f012a0d6696dd5a5d6f909a5c69cf98209832f3ac67e2660f8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyInnerLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyOuterLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyControl NLAFFTClientPolynomialTallSkinnyBody NLAFFTClientPolynomialTallSkinnyState
open NLAFFTClientPolynomialTallSkinnyInnerLoop
variable {q R : ℕ}

structure Invariant (K q R : ℕ) (L : Layout) (initial : MachineState) (outer : ℕ)
    (s : MachineState) : Prop where
  counted : Counted L s
  outer_eq : s.indices 15100=outer
  rowStart_eq : s.indices 15101=outer*L.order
  memoryFrame : ∀ z, (z < L.output ∨ outputEnd L ≤ z) →
    (z < L.arena ∨ arenaEnd K q R L ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i, 15200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (K q R : ℕ) (L : Layout) (initial s : MachineState)
    (outer pc : ℕ) (h : Invariant K q R L initial outer s) :
    Invariant K q R L initial outer {s with pc:=pc} := by
  exact ⟨counted_transfer L s _ h.counted (fun _ _ => rfl),h.outer_eq,h.rowStart_eq,
    h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem body_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer : ℕ) (initial s : MachineState)
    (hpc : s.pc=address K scheme 10) (hInv : Invariant K q R L initial outer s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      ticks ≤ NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+6 ∧
      (tallSkinnyProgram K scheme)[t.pc]?=some (.indexAdd 15100 15100 15011 (address K scheme 9)) ∧
      t.indices 15100=outer ∧ t.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order ∧
      t.indices 15011=1 ∧ Invariant K q R L initial (outer+1) (countedLoopBump t 15100 15011 (address K scheme 9)) := by
  have hKeepsInit : ∀ a∈innerInitialAssignments, ¬paramSlot (destination a) := by
    simp [innerInitialAssignments,destination,paramSlot]
  have hWritesInit : ∀ a∈innerInitialAssignments, destination a < 15200 := by
    simp [innerInitialAssignments,destination]
  obtain ⟨ready,hEI,hPR,hCR,hIM,hIR,hII,hIH⟩:=settings_execute K scheme L innerInitialAssignments
    10 11 (by decide) rfl hKeepsInit hWritesInit s hpc hInv.counted.params
  let u:=run innerInitialAssignments {s with pc:=0}
  have hInit : Counted L {s with pc:=0}:=counted_transfer L s _ hInv.counted (fun _ _ => rfl)
  have hU : Counted L u:=counted_run_high L innerInitialAssignments {s with pc:=0} hInit
    (by simp [innerInitialAssignments,destination])
  have hReadyCounted : Counted L ready:=counted_transfer_low L u ready hU (fun i _ _ => congrFun hII i)
  have hpU:=inner_initial_pointers L outer {s with pc:=0} hInv.outer_eq hInv.rowStart_eq
  have hpReady : Pointers L outer 0 ready:=pointers_transfer L outer 0 u ready hpU
    (fun i _ => congrFun hII i)
  have hInnerInv : NLAFFTClientPolynomialTallSkinnyInnerLoop.Invariant K q R L initial outer 0 ready := by
    refine ⟨hReadyCounted,hpReady,?_,?_,?_⟩
    · intro z hz hzt
      exact (congrFun hIM z).trans (hInv.memoryFrame z hz hzt)
    · intro i hi
      exact (hIH i hi).trans (hInv.indexFrame i hi)
    · intro i hi
      exact (congrFun hIR i).trans (hInv.realFrame i hi)
  obtain ⟨ti,v,hEL,hPV,hTL,hFinal⟩:=inner_loop_execute K scheme hK hq L outer initial ready hPR
    hInnerInv hCols hKeep hLeft hRight hBefore
  have hKeepsAdvance : ∀ a∈outerAdvanceAssignments, ¬paramSlot (destination a) := by
    simp [outerAdvanceAssignments,destination,paramSlot]
  have hWritesAdvance : ∀ a∈outerAdvanceAssignments, destination a < 15200 := by
    simp [outerAdvanceAssignments,destination]
  obtain ⟨t,hEA,hPT,hCT,hAM,hAR,hAI,hAH⟩:=settings_execute K scheme L outerAdvanceAssignments
    20 21 (by decide) rfl hKeepsAdvance hWritesAdvance v hPV hFinal.counted.params
  let a:=run outerAdvanceAssignments {v with pc:=0}
  have hVInit : Counted L {v with pc:=0}:=counted_transfer L v _ hFinal.counted (fun _ _ => rfl)
  have hA : Counted L a:=counted_run_high L outerAdvanceAssignments {v with pc:=0} hVInit
    (by simp [outerAdvanceAssignments,destination])
  have hCounted : Counted L t:=counted_transfer_low L a t hA (fun i _ _ => congrFun hAI i)
  have hpVInit : Pointers L outer (NLAThinProductBlocking.blockCount L.inner L.order) {v with pc:=0}:=
    pointers_transfer L outer _ v _ hFinal.pointers (fun _ _ => rfl)
  have hpA:=outer_advanced_pointers L outer _ {v with pc:=0} hVInit.params hpVInit (address K scheme 9)
  have hBumpIndices : (countedLoopBump t 15100 15011 (address K scheme 9)).indices=
      (countedLoopBump a 15100 15011 (address K scheme 9)).indices := by
    simp only [countedLoopBump,hAI,a]
  have hpNext : Pointers L (outer+1) (NLAThinProductBlocking.blockCount L.inner L.order)
      (countedLoopBump t 15100 15011 (address K scheme 9)):=
    pointers_transfer L (outer+1) _ _ _ hpA (fun i _ => congrFun hBumpIndices i)
  have hCounter : t.indices 15100=outer := by
    simp [hAI,outerAdvanceAssignments,run,applyAssignment,destination,value,hFinal.pointers.outer_eq]
  have hEI3 : execute (tallSkinnyProgram K scheme) 3 s=some ready := by
    simpa [innerInitialAssignments] using hEI
  have hEA2 : execute (tallSkinnyProgram K scheme) 2 v=some t := by
    simpa [outerAdvanceAssignments] using hEA
  have he : execute (tallSkinnyProgram K scheme) (3+ti+2) s=some t := by
    rw [execute_add,execute_add,hEI3,Option.bind_some,hEL,Option.bind_some]
    exact hEA2
  refine ⟨3+ti+2,t,he,by omega,?_,hCounter,hCounted.rows,hCounted.params.one_eq,?_⟩
  · rw [hPT]
    exact outer_bump_instruction K scheme
  · refine ⟨counted_bump L t hCounted 15100 15011 (address K scheme 9) (by omega),
      hpNext.outer_eq,hpNext.rowStart_eq,?_,?_,?_⟩
    · intro z hz hzt
      exact (congrFun hAM z).trans (hFinal.memoryFrame z hz hzt)
    · intro i hi
      have hn : i ≠ 15100 := by omega
      simpa [countedLoopBump,hn] using (hAH i hi).trans (hFinal.indexFrame i hi)
    · intro i hi
      exact (congrFun hAR i).trans (hFinal.realFrame i hi)

theorem outer_loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (initial s : MachineState)
    (hpc : s.pc=address K scheme 9) (hInv : Invariant K q R L initial 0 s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 22 ∧
      ticks ≤ NLAThinProductBlocking.blockCount L.rows L.order*
        (NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+8)+1 ∧
      Invariant K q R L initial (NLAThinProductBlocking.blockCount L.rows L.order) t := by
  let Inv:=Invariant K q R L initial
  have hBody : ∀ (outer : ℕ) (u : MachineState),
      outer < NLAThinProductBlocking.blockCount L.rows L.order → u.pc=address K scheme 9 →
      u.indices 15100=outer → u.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order →
      u.indices 15011=1 → Inv outer u →
      ∃ (ticks : ℕ) (v : MachineState),
        execute (tallSkinnyProgram K scheme) ticks {u with pc:=address K scheme 10}=some v ∧
        ticks ≤ NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+6 ∧
        (tallSkinnyProgram K scheme)[v.pc]?=some (.indexAdd 15100 15100 15011 (address K scheme 9)) ∧
        v.indices 15100=outer ∧ v.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order ∧
        v.indices 15011=1 ∧ Inv (outer+1) (countedLoopBump v 15100 15011 (address K scheme 9)) := by
    intro outer u _ _ _ _ _ hu
    exact body_execute K scheme hK hq L outer initial {u with pc:=address K scheme 10}
      rfl (invariant_pc K q R L initial u outer (address K scheme 10) hu) hCols hKeep hLeft hRight hBefore
  obtain ⟨ticks,t,he,hpt,hCounter,hCount,hOne,hFinal,ht⟩:=
    countedLoop_execution_at (tallSkinnyProgram K scheme) 15100 15026 15011
      (address K scheme 9) (address K scheme 10) (address K scheme 22)
      (NLAThinProductBlocking.blockCount L.rows L.order)
      (NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+6)
      (by decide) (by decide) (outer_guard_instruction K scheme) Inv hBody
      (NLAThinProductBlocking.blockCount L.rows L.order) 0 s (by omega)
      hpc hInv.outer_eq hInv.counted.rows hInv.counted.params.one_eq hInv
  have hI : Invariant K q R L initial (NLAThinProductBlocking.blockCount L.rows L.order) t := by
    exact ⟨counted_transfer L {t with pc:=address K scheme 9} t hFinal.counted (fun _ _ => rfl),
      hFinal.outer_eq,hFinal.rowStart_eq,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hI⟩

end NLAFFTClientPolynomialTallSkinnyOuterLoop
