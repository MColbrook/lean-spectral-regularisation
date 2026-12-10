module

public import SpectralRegularisation.Implementation.LiveSchurUpdateProgramWork

@[expose] public section

noncomputable section
namespace NLALiveSchurUpdateTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
  NLAStructuredSchurUpdateRoot NLAStructuredSchurUpdateWords NLALiveSchurUpdateProgram
open NLASkinnyDenseSetup (readRect_low_frame)

theorem readRect_after_frame (rows cols base stop : ℕ) (original final : ℕ → ℝ)
    (hStart : stop ≤ base) (hFrame : ∀ x, stop ≤ x → final x = original x) :
    readRect final base rows cols = readRect original base rows cols := by
  funext i j
  apply Complex.ext <;> simp only [readRect]
  · exact hFrame _ (by omega)
  · exact hFrame _ (by omega)

/-- Actual copied-down retained factors. Higher temporary memory is no longer
live in the result specification; this does not itself assert a DFS bound. -/
theorem live_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (left right : ℕ) (s : MachineState) (h : Inputs d s)
    (hLeft : s.indices 2400 = left) (hRight : s.indices 2401 = right)
    (hSeparate : d.outU+words d ≤ d.outV ∨ d.outV+words d ≤ d.outU)
    (hOrder : left+words d ≤ right) (hBefore : right+words d ≤ min d.outU d.outV) :
    ∃ ticks final, ChainExecution (NLALiveSchurUpdateProgram.sources scheme) s ticks final ∧
      ticks ≤ liveClock q R d ∧
      readRect final.memory d.outU d.n d.w = readRect s.memory d.u2 d.n d.w-
        readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory d.outV d.w d.n = readRect s.memory d.v2 d.w d.n-
        readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory left d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory right d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      Caches d final ∧
      (∀ x, x < left → final.memory x = s.memory x) ∧
      (∀ x, (x < left ∨ left+words d ≤ x) → (x < right ∨ right+words d ≤ x) →
        (x < d.outU ∨ d.outU+words d ≤ x) → (x < d.outV ∨ d.outV+words d ≤ x) →
        (x < freshBase d ∨ NLAStructuredSchurUpdateGeometry.workspaceEnd q R d ≤ x) →
          final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tu,computed,hUpdate,htUpdate,hU,hV,hL,hR,hCache,hmUpdate,hiUpdate,hrUpdate⟩ :=
    update_trace scheme hq d s h hSeparate
  have hLU : left+words d ≤ d.outU := hOrder.trans ((Nat.le_add_right right (words d)).trans (hBefore.trans (min_le_left _ _)))
  have hRU : right+words d ≤ d.outU := hBefore.trans (min_le_left _ _)
  have hRV : right+words d ≤ d.outV := hBefore.trans (min_le_right _ _)
  have hLV : left+words d ≤ d.outV := hOrder.trans ((Nat.le_add_right right (words d)).trans hRV)
  have hUBase : d.outU ≤ freshBase d := by
    have hEnd := (thin_sources_before_fresh d).2.2.2.2.1
    omega
  have hFreshR : freshBase d ≤ tempR d :=
    (NLAStructuredSchurUpdateGeometry.temp_bounds d).1.trans (NLAStructuredSchurUpdateGeometry.temp_bounds d).2.1
  have hLArgs : (run leftCopyArguments {computed with pc := 0}).indices 0 = 2*d.n*d.w ∧
      (run leftCopyArguments {computed with pc := 0}).indices 15 = freshBase d ∧
      (run leftCopyArguments {computed with pc := 0}).indices 16 = left := by
    simp [leftCopyArguments,run,applyAssignment,value,destination,hCache.words_eq,hCache.fresh_eq,hCache.zero,
      hiUpdate 2400 (by decide),hLeft,words]
  have hLFrame (i : ℕ) (hi : 1850 ≤ i) :
      (run leftCopyArguments {computed with pc := 0}).indices i = computed.indices i := by
    apply run_index_outside
    simp [leftCopyArguments,destination]
    omega
  obtain ⟨tl,copied,heL,htL,hCopied,hCopiedCache,hmL,hiL,hrL⟩ :=
    copy_call leftCopyArguments d.n d.w (freshBase d) left d computed hCache hLArgs hLFrame
      (Or.inl (by simpa only [words] using hLU.trans hUBase))
  rw [hL] at hCopied
  have hRSource := readRect_after_frame d.w d.n (tempR d) (left+words d) computed.memory copied.memory
    (hLU.trans (hUBase.trans hFreshR)) (by intro x hx;exact hmL x (Or.inr (by simpa only [words] using hx)))
  have hRArgs : (run rightCopyArguments {copied with pc := 0}).indices 0 = 2*d.w*d.n ∧
      (run rightCopyArguments {copied with pc := 0}).indices 15 = tempR d ∧
      (run rightCopyArguments {copied with pc := 0}).indices 16 = right := by
    simp [rightCopyArguments,run,applyAssignment,value,destination,hCopiedCache.words_eq,hCopiedCache.r_eq,hCopiedCache.zero,
      hiL 2401 (by decide),hiUpdate 2401 (by decide),hRight,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hRFrame (i : ℕ) (hi : 1850 ≤ i) :
      (run rightCopyArguments {copied with pc := 0}).indices i = copied.indices i := by
    apply run_index_outside
    simp [rightCopyArguments,destination]
    omega
  obtain ⟨tr,final,heR,htR,hRightValue,hFinal,hmR,hiR,hrR⟩ :=
    copy_call rightCopyArguments d.w d.n (tempR d) right d copied hCopiedCache hRArgs hRFrame
      (Or.inl (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hRU.trans (hUBase.trans hFreshR)))
  rw [hRSource,hR] at hRightValue
  have hUAfterL := readRect_after_frame d.n d.w d.outU (left+words d) computed.memory copied.memory hLU
    (by intro x hx;exact hmL x (Or.inr (by simpa only [words] using hx)))
  have hVAfterL := readRect_after_frame d.w d.n d.outV (left+words d) computed.memory copied.memory hLV
    (by intro x hx;exact hmL x (Or.inr (by simpa only [words] using hx)))
  have hUFinal := readRect_after_frame d.n d.w d.outU (right+words d) copied.memory final.memory hRU
    (by intro x hx;exact hmR x (Or.inr (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx)))
  have hVFinal := readRect_after_frame d.w d.n d.outV (right+words d) copied.memory final.memory hRV
    (by intro x hx;exact hmR x (Or.inr (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx)))
  rw [hUAfterL,hU] at hUFinal
  rw [hVAfterL,hV] at hVFinal
  have hLFinal := readRect_low_frame copied.memory final.memory left d.n d.w right
    (by simpa only [words] using hOrder) (by intro x hx;exact hmR x (Or.inl hx))
  rw [hCopied] at hLFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append hUpdate heL) heR
  refine ⟨tu+tl+tr,final,?_,?_,hUFinal,hVFinal,hLFinal,hRightValue,hFinal,?_,?_,?_,?_⟩
  · simpa only [NLALiveSchurUpdateProgram.sources,List.append_assoc,List.cons_append,List.nil_append] using hAll
  · change tl ≤ 12*d.n*d.w+3+8 at htL
    change tr ≤ 12*d.w*d.n+3+8 at htR
    unfold liveClock
    nlinarith only [htUpdate,htL,htR]
  · intro x hx
    have h0 : x < right := by omega
    have h1 : x < d.outU := by omega
    have h2 : x < d.outV := by omega
    have h3 : x < freshBase d := by omega
    exact (hmR x (Or.inl h0)).trans ((hmL x (Or.inl hx)).trans
      (hmUpdate x (Or.inl h1) (Or.inl h2) (Or.inl h3)))
  · intro x hoL hoR hoU hoV hw
    have hoR' : x < right ∨ right+2*d.w*d.n ≤ x := by
      simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hoR
    exact (hmR x hoR').trans ((hmL x (by simpa only [words] using hoL)).trans (hmUpdate x hoU hoV hw))
  · intro i hi
    exact (hiR i (by omega)).trans ((hiL i (by omega)).trans (hiUpdate i hi))
  · intro i hi
    exact (hrR i hi).trans ((hrL i hi).trans (hrUpdate i hi))

end NLALiveSchurUpdateTrace
