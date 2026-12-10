module

/- Attributed source port of BatchedPolynomialJoinInnerSemanticWork; original pinned source SHA256 031864847003fa029d1240ef3c50dd5e04033256ea27b1f85bceaac2f7d83af5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinInnerLoopWork
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinBodyPhysicalWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinContentWork

@[expose] public section

/-! Actual inner execution/frame protocol. The shifted polynomial meaning
is refined separately from the derived complex-word updates. -/
noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinInnerSemantic
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady NLABatchedPolynomialJoinBody

structure Invariant (L : Layout) (initial : MachineState) (row col : ℕ) (s : MachineState) : Prop extends
    NLABatchedPolynomialJoinInnerLoop.Invariant L initial row col s where
  content : NLAFFTClientBatchedPolynomialJoinContent.Content L initial.memory s.memory row col

theorem invariant_pc (L : Layout) (initial s : MachineState) (row col pc : ℕ)
    (h : Invariant L initial row col s) : Invariant L initial row col {s with pc:=pc} := by
  exact ⟨NLABatchedPolynomialJoinInnerLoop.invariant_pc L initial s row col pc h.toInvariant,h.content⟩

theorem inner_loop_execute (L : Layout) (row : ℕ) (initial s : MachineState)
    (hpc : s.pc=address 4) (hInv : Invariant L initial row 0 s) (hr : row<L.rows)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ t.pc=address 9 ∧
      ticks ≤ L.cols*(22*addCount L row+15)+1 ∧ Invariant L initial row L.cols t := by
  let Inv:=Invariant L initial row
  have hBody : ∀ (col : ℕ) (u : MachineState), col<L.cols → u.pc=address 4 →
      u.indices 16601=col → u.indices 16501=L.cols → u.indices 16509=1 → Inv col u →
      ∃ ticks v, execute joinProgram ticks {u with pc:=address 5}=some v ∧
        ticks ≤ 22*addCount L row+13 ∧
        joinProgram[v.pc]?=some (.indexAdd 16601 16601 16509 (address 4)) ∧
        v.indices 16601=col ∧ v.indices 16501=L.cols ∧ v.indices 16509=1 ∧
        Inv (col+1) (countedLoopBump v 16601 16509 (address 4)) := by
    intro col u hcol _ _ _ _ hu
    have hUI:=invariant_pc L initial u row col (address 5) hu
    obtain ⟨tb,v,heb,htb,hBump,hParams,hCounter,hPointers,hAlpha,hWords,hPhysical,hMem,hIdx,hReal⟩:=
      NLABatchedPolynomialJoinBodyPhysical.body_execute_physical L row col {u with pc:=address 5} rfl hUI.params hUI.pointers hr hcol hUI.alpha hBefore
    have hContentNext:=NLAFFTClientBatchedPolynomialJoinContent.content_step L initial.memory u.memory v.memory row col
      hr hcol hu.content (fun z hz => hu.memoryFrame z (Or.inl hz)) hBefore hWords hPhysical
    refine ⟨tb,v,heb,htb,hBump,hCounter,hParams.cols_eq,hParams.one_eq,?_,hContentNext⟩
    refine ⟨params_bump L v hParams 16601 16509 (address 4) (by omega),hPointers,?_,?_,?_,?_⟩
    · simpa only [NLAToomWeightedAccumulate.inputValue,countedLoopBump] using hAlpha
    · intro z hz
      exact (hMem z hz).trans (hu.memoryFrame z hz)
    · intro i hi
      have hn : i≠16601 := by omega
      simpa only [countedLoopBump,Function.update_of_ne hn] using (hIdx i hi).trans (hu.indexFrame i hi)
    · intro i hi
      exact (hReal i hi).trans (hu.realFrame i hi)
  obtain ⟨ticks,t,he,hpt,hCounter,hCount,hOne,hFinal,ht⟩:=
    countedLoop_execution_at joinProgram 16601 16501 16509 (address 4) (address 5) (address 9)
      L.cols (22*addCount L row+13) (by decide) (by decide) inner_guard_instruction Inv hBody
      L.cols 0 s (by omega) hpc hInv.pointers.col_eq hInv.params.cols_eq hInv.params.one_eq hInv
  have hInvT : Invariant L initial row L.cols t := by
    refine ⟨⟨params_transfer L {t with pc:=address 4} t hFinal.params (fun _ _ => rfl),?_,?_,
      hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩,hFinal.content⟩
    · exact pointers_transfer L row L.cols {t with pc:=address 4} t hFinal.pointers (fun _ _ => rfl)
    · simpa only [NLAToomWeightedAccumulate.inputValue] using hFinal.alpha
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hInvT⟩

end NLAFFTClientBatchedPolynomialJoinInnerSemantic

