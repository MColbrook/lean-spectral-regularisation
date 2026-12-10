module

public import SpectralRegularisation.Implementation.StructuredSchurUpdatePrefixWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateTailWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
open NLAStructuredSchurUpdateGeometry NLAStructuredSchurUpdatePrefix NLAStructuredSchurUpdateTail
open NLAStructuredSchurUpdateWords (rectangular_copy_values)
open NLASkinnyDenseSetup (readRect_low_frame)

theorem readRect_mid_frame (d : Data) (rows cols base : ℕ) (original final : ℕ → ℝ)
    (hBase : freshBase d ≤ base) (hEnd : base+2*rows*cols ≤ tempU d)
    (hFrame : ∀ x, freshBase d ≤ x → x < tempU d → final x = original x) :
    readRect final base rows cols = readRect original base rows cols := by
  apply rectangular_copy_values rows cols base base original final
  intro i hi
  exact hFrame (base+i) (by omega) (by omega)

theorem update_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s)
    (hSeparate : d.outU+words d ≤ d.outV ∨ d.outV+words d ≤ d.outU) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ updateClock q R d ∧
      readRect final.memory d.outU d.n d.w = readRect s.memory d.u2 d.n d.w-
        readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory d.outV d.w d.n = readRect s.memory d.v2 d.w d.n-
        readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory (freshBase d) d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (tempR d) d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      Caches d final ∧
      (∀ x, (x < d.outU ∨ d.outU+words d ≤ x) → (x < d.outV ∨ d.outV+words d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tp,computed,hPrefix,htPrefix,hL,hCL,hR,hRB,hCaches,hmPrefix,hiPrefix,hrPrefix⟩ := prefix_trace scheme hq d s h
  have hLow (x : ℕ) (hx : x < freshBase d) : computed.memory x = s.memory x := hmPrefix x (Or.inl hx)
  have hU2 := readRect_low_frame s.memory computed.memory d.u2 d.n d.w (freshBase d)
    (thin_sources_before_fresh d).2.1 hLow
  have hV2 := readRect_low_frame s.memory computed.memory d.v2 d.w d.n (freshBase d)
    (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using (thin_sources_before_fresh d).2.2.2.1) hLow
  obtain ⟨tt,final,hTail,htTail,hU,hV,hFinal,hMid,hmTail,hiTail,hrTail⟩ := tail_trace d computed hCaches hSeparate
  rw [hU2,hCL] at hU
  rw [hV2,hRB] at hV
  have hb := temp_bounds d
  have hLFinal := readRect_mid_frame d d.n d.w (freshBase d) computed.memory final.memory
    (le_refl _) (by change tempCL d ≤ tempU d;exact (hb.2.1.trans hb.2.2.1).trans hb.2.2.2.1) hMid
  rw [hL] at hLFinal
  have hRFinal := readRect_mid_frame d d.w d.n (tempR d) computed.memory final.memory
    (hb.1.trans hb.2.1)
    (by simpa only [tempRB,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hb.2.2.2.1) hMid
  rw [hR] at hRFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append hPrefix hTail
  refine ⟨tp+tt,final,?_,?_,hU,hV,hLFinal,hRFinal,hFinal,?_,?_,?_⟩
  · simpa only [sources,prefixSources,tailSources,List.cons_append,List.nil_append] using hAll
  · unfold updateClock
    omega
  · intro x hoU hoV hw
    have hTailWork : x < tempU d ∨ temporaryEnd d ≤ x := by
      rcases hw with hx|hx
      · left
        have hFU : freshBase d ≤ tempU d := ((hb.1.trans hb.2.1).trans hb.2.2.1).trans hb.2.2.2.1
        omega
      · exact Or.inr ((local_ends q R d).1.trans hx)
    exact (hmTail x hoU hoV hTailWork).trans (hmPrefix x hw)
  · intro i hi;exact (hiTail i hi).trans (hiPrefix i hi)
  · intro i hi;exact (hrTail i hi).trans (hrPrefix i hi)

theorem updateProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (updateProgram scheme).length = programSize (sources scheme)+1 := by
  simp [updateProgram,chainCode_length,programSize]

/-- ONE fixed width-preserving generator-update program. The input K is an
ordinary stored matrix, and the conclusion computes its two Schur factors;
this statement neither assumes nor claims the full inverse controller. -/
theorem updateProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s)
    (hSeparate : d.outU+words d ≤ d.outV ∨ d.outV+words d ≤ d.outU) :
    ∃ ticks final, execute (updateProgram scheme) ticks s = some final ∧ Halted (updateProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ updateClock q R d ∧
      readRect final.memory d.outU d.n d.w = readRect s.memory d.u2 d.n d.w-
        readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory d.outV d.w d.n = readRect s.memory d.v2 d.w d.n-
        readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory (freshBase d) d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (tempR d) d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      Caches d final ∧
      (∀ x, (x < d.outU ∨ d.outU+words d ≤ x) → (x < d.outV ∨ d.outV+words d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hU,hV,hL,hR,hCaches,hm,hi,hr⟩ := update_trace scheme hq d s h hSeparate
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hU,hV,hL,hR,
    Caches.transfer d hCaches (by intro i hlo hhi;rfl),hm,hi,hr⟩
  change (updateProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [updateProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStructuredSchurUpdateRoot

