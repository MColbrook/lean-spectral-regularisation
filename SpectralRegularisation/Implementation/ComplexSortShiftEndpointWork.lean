module

public import SpectralRegularisation.Implementation.ComplexSortShiftExecutionWork

@[expose] public section

/-! Final original-data contract of the complete copy-sort-shift program.
All three complex spans are ordinary inputs; pairwise separation is explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShift
open DeterministicSpectralRegularisation NLAComplexSortShiftProgram NLAComplexSortShiftExecution
  NLAComplexSelectionMemory

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  metadata : ∀ i,7 ≤ i → i < 96900 → final.indices i=initial.indices i
  high_indices : ∀ i,98000 ≤ i → final.indices i=initial.indices i
  step : final.registers 190=initial.registers 190
  real_frame : ∀ i,195 ≤ i → final.registers i=initial.registers i
  input_words : ∀ j < initial.indices 96000,word final.memory (initial.indices 96001) j=
    word initial.memory (initial.indices 96001) j
  permutation : ∃ σ : Equiv.Perm (Fin (initial.indices 96000)),
    ∀ j : Fin (initial.indices 96000),word final.memory (initial.indices 96002) j=
      word initial.memory (initial.indices 96001) (σ j)
  ordered : Monotone (fun j : Fin (initial.indices 96000)=>
    (word final.memory (initial.indices 96002) j).re)
  shifted_words : ∀ j < initial.indices 96000,word final.memory (initial.indices 96003) j=
    word final.memory (initial.indices 96002) j+Complex.ofReal ((j:ℝ)*initial.registers 190)
  memory_frame : ∀ x,
    (x < initial.indices 96002 ∨ initial.indices 96002+2*initial.indices 96000 ≤ x) →
    (x < initial.indices 96003 ∨ initial.indices 96003+2*initial.indices 96000 ≤ x) →
    final.memory x=initial.memory x

theorem stages_to_result (initial start sorted final : MachineState) (ticks : ℕ)
    (he : execute fullProgram ticks initial=some final) (h : Stages initial start sorted final)
    (his : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96002 ∨
      initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96001)
    (hit : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96001)
    (hst : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    Result initial final := by
  have hn : start.indices 96000=initial.indices 96000 := h.metadata _ (by omega) (by omega)
  have hb : start.indices 96002=initial.indices 96002 := h.metadata _ (by omega) (by omega)
  have hsm (i : ℕ) (hl : 7 ≤ i) (hh : i < 96900) : sorted.indices i=initial.indices i :=
    (h.sort_result.index_frame i (Or.inl (by omega))).trans (h.metadata i hl hh)
  have hsn : sorted.indices 96000=initial.indices 96000 := hsm _ (by omega) (by omega)
  have hsb : sorted.indices 96002=initial.indices 96002 := hsm _ (by omega) (by omega)
  have hso : sorted.indices 96003=initial.indices 96003 := hsm _ (by omega) (by omega)
  have hf (x : ℕ) (hx : x < initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ x) : final.memory x=sorted.memory x := by
    exact h.shift_result.memory_frame x (by simpa only [hsn,hso] using hx)
  have hs (x : ℕ) (hx : x < initial.indices 96002 ∨
      initial.indices 96002+2*initial.indices 96000 ≤ x) : sorted.memory x=start.memory x := by
    exact h.sort_result.memory_frame x (by simpa only [hn,hb] using hx)
  have hm (x : ℕ)
      (hx : x < initial.indices 96002 ∨ initial.indices 96002+2*initial.indices 96000 ≤ x)
      (hy : x < initial.indices 96003 ∨ initial.indices 96003+2*initial.indices 96000 ≤ x) :
      final.memory x=initial.memory x :=
    (hf x hy).trans ((hs x hx).trans (h.memory_frame x hx))
  have hread (j : ℕ) (hj : j < initial.indices 96000) :
      word final.memory (initial.indices 96002) j=word sorted.memory (initial.indices 96002) j := by
    apply Complex.ext
    · exact hf _ (by rcases hst with hh|hh <;> omega)
    · exact hf _ (by rcases hst with hh|hh <;> omega)
  refine ⟨?_,?_,execute_keeps_large_indices fullProgram 98000 ticks initial final index_writes he,
    NLARealRegisterFrames.execute_keeps_real fullProgram 190 ticks initial final keeps_step he,
    NLARealRegisterFrames.execute_keeps_large_reals fullProgram 195 ticks initial final real_writes he,
    ?_,?_,?_,?_,hm⟩
  · exact (h.shift_result.index_frame 0 (Or.inl (by omega))).trans
      ((h.sort_result.index_frame 0 (Or.inl (by omega))).trans h.dimension)
  · intro i hi hh
    exact (h.shift_result.index_frame i (Or.inl (by omega))).trans (hsm i hi hh)
  · intro j hj
    apply Complex.ext
    · exact hm _ (by rcases his with hh|hh <;> omega) (by rcases hit with hh|hh <;> omega)
    · exact hm _ (by rcases his with hh|hh <;> omega) (by rcases hit with hh|hh <;> omega)
  · have hperm:=h.sort_result.permutation
    rw [hn,hb] at hperm
    obtain ⟨σ,hσ⟩:=hperm
    refine ⟨σ,?_⟩
    intro j
    exact (hread j j.isLt).trans ((hσ j).trans (h.words (σ j) (σ j).isLt))
  · have horder:=h.sort_result.ordered
    rw [hn,hb] at horder
    intro i j hij
    change (word final.memory (initial.indices 96002) i).re≤
      (word final.memory (initial.indices 96002) j).re
    rw [hread i i.isLt,hread j j.isLt]
    exact horder hij
  · intro j hj
    have hw:=h.shift_result.words j (by simpa only [hsn] using hj)
    have hstep : sorted.registers 190=initial.registers 190 :=
      (h.sort_result.real_frame 190 (Or.inr (by omega))).trans h.step
    change word final.memory (sorted.indices 96003) j=
      word sorted.memory (sorted.indices 96002) j+Complex.ofReal ((j:ℝ)*sorted.registers 190) at hw
    rw [hso,hsb,hstep] at hw
    exact hw.trans (congrArg (fun z=>z+Complex.ofReal ((j:ℝ)*initial.registers 190)) (hread j hj).symm)

theorem fullProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (his : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96002 ∨
      initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96001)
    (hit : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96001)
    (hst : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∃ ticks final,execute fullProgram ticks initial=some final ∧ Halted fullProgram final ∧
      final.pc=73 ∧ ticks ≤ 8*(initial.indices 96000)^2+44*initial.indices 96000+31 ∧
      Result initial final := by
  obtain ⟨ticks,final,start,sorted,he,hh,hpc,hclock,hstages⟩:=actual_stages initial hp his hst
  exact ⟨ticks,final,he,hh,hpc,hclock,stages_to_result initial start sorted final ticks he hstages his hit hst⟩

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.dimension,h.metadata,h.high_indices,h.step,h.real_frame,h.input_words,
    h.permutation,h.ordered,h.shifted_words,h.memory_frame⟩

theorem fullProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (his : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96002 ∨
      initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96001)
    (hit : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96001)
    (hst : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∃ ticks final,execute (embedProgram before fullProgram after stop) ticks initial=some final ∧
      (embedProgram before fullProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+73 ∧
      ticks ≤ 8*(initial.indices 96000)^2+44*initial.indices 96000+31 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=fullProgram_correct {initial with pc:=0} rfl his hit hst
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before fullProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,embedProgram_halt_target before _ after stop result hh,
    congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.dimension,hfinal.metadata,hfinal.high_indices,hfinal.step,hfinal.real_frame,hfinal.input_words,
      hfinal.permutation,hfinal.ordered,hfinal.shifted_words,hfinal.memory_frame⟩⟩

end NLAComplexSortShift
end
