module

public import SpectralRegularisation.Implementation.RectangularCropRowsWork

@[expose] public section

noncomputable section
namespace NLARectangularCropLoop
open DeterministicSpectralRegularisation NLARectangularCropRows

structure Invariant (rows stride cols source destination : ℕ) (original : ℕ → ℝ)
    (r : ℕ) (s : MachineState) : Prop where
  zero : s.indices 1411 = 0
  one : s.indices 1412 = 1
  source_step : s.indices 1416 = 2*stride
  words : s.indices 1417 = 2*cols
  source_pointer : s.indices 1414 = source+2*r*stride
  destination_pointer : s.indices 1415 = destination+2*r*cols
  frame : ∀ x, x < destination ∨ destination+2*rows*cols ≤ x → s.memory x = original x
  copied : ∀ i < r, ∀ j < 2*cols,
    s.memory (destination+2*i*cols+j) = original (source+2*i*stride+j)

theorem row_separate (rows stride cols source destination r : ℕ) (hr : r < rows)
    (hc : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ destination ∨ destination+2*rows*cols ≤ source) :
    source+2*r*stride+2*cols ≤ destination+2*r*cols ∨
      destination+2*r*cols+2*cols ≤ source+2*r*stride := by
  have hs := row_end_le rows stride cols r hr hc
  have hd := row_end_le rows cols cols r hr (le_refl cols)
  rcases hSeparate with h|h
  · left;omega
  · right;omega

theorem source_word_outside (rows stride cols source destination r j : ℕ)
    (hr : r < rows) (hj : j < 2*cols) (hc : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ destination ∨ destination+2*rows*cols ≤ source) :
    source+2*r*stride+j < destination ∨ destination+2*rows*cols ≤ source+2*r*stride+j := by
  have hs := row_end_le rows stride cols r hr hc
  rcases hSeparate with h|h
  · left;omega
  · right;omega

theorem previous_word_before (destination cols i r j : ℕ) (hi : i < r) (hj : j < 2*cols) :
    destination+2*i*cols+j < destination+2*r*cols := by
  have h := Nat.mul_le_mul_right cols (show i+1 ≤ r by omega)
  nlinarith

theorem loop_body (rows stride cols source destination : ℕ) (original : ℕ → ℝ)
    (hc : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ destination ∨ destination+2*rows*cols ≤ source)
    (r : ℕ) (s : MachineState) (hr : r < rows) (hp : s.pc = 8)
    (hCounter : s.indices 1410 = r) (hLimit : s.indices 1400 = rows)
    (hOne : s.indices 1412 = 1) (h : Invariant rows stride cols source destination original r s) :
    ∃ ticks final, execute cropProgram ticks {s with pc := 9} = some final ∧
      ticks ≤ 12*cols+11 ∧ final.pc = 25 ∧ final.indices 1410 = r ∧
      final.indices 1400 = rows ∧ final.indices 1412 = 1 ∧
      Invariant rows stride cols source destination original (r+1)
        (countedLoopBump final 1410 1412 8) := by
  obtain ⟨t,final,he,ht,hpFinal,hWords,hm,hs,hd,hi⟩ :=
    row_execute (2*cols) (source+2*r*stride) (destination+2*r*cols) {s with pc := 9}
      rfl h.zero h.words h.source_pointer h.destination_pointer
      (row_separate rows stride cols source destination r hr hc hSeparate)
  refine ⟨t,final,he,by omega,hpFinal,(hi 1410 (by decide) (by decide) (by decide)).trans hCounter,
    (hi 1400 (by decide) (by decide) (by decide)).trans hLimit,
    (hi 1412 (by decide) (by decide) (by decide)).trans hOne,?_⟩
  have hEnd := row_end_le rows cols cols r hr (le_refl cols)
  constructor
  · simpa [countedLoopBump] using (hi 1411 (by decide) (by decide) (by decide)).trans h.zero
  · simpa [countedLoopBump] using (hi 1412 (by decide) (by decide) (by decide)).trans h.one
  · simpa [countedLoopBump] using (hi 1416 (by decide) (by decide) (by decide)).trans h.source_step
  · simpa [countedLoopBump] using (hi 1417 (by decide) (by decide) (by decide)).trans h.words
  · simpa [countedLoopBump,h.source_step,Nat.mul_add,Nat.add_mul,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hs
  · simpa [countedLoopBump,Nat.mul_add,Nat.add_mul,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hd
  · intro x hx
    exact (hm x (by rcases hx with hx|hx;left;omega;right;omega)).trans (h.frame x hx)
  · intro i hi' j hj
    by_cases hir : i < r
    · exact (hm _ (Or.inl (previous_word_before destination cols i r j hir hj))).trans (h.copied i hir j hj)
    · have hir : i = r := by omega
      subst i
      exact (hWords j hj).trans (h.frame _ (source_word_outside rows stride cols source destination r j hr hj hc hSeparate))

theorem loop_execute (rows stride cols source destination : ℕ) (original : ℕ → ℝ)
    (hc : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ destination ∨ destination+2*rows*cols ≤ source)
    (s : MachineState) (hp : s.pc = 8) (hCounter : s.indices 1410 = 0)
    (hLimit : s.indices 1400 = rows) (hOne : s.indices 1412 = 1)
    (h : Invariant rows stride cols source destination original 0 s) :
    ∃ ticks final, execute cropProgram ticks s = some final ∧ final.pc = 26 ∧
      Invariant rows stride cols source destination original rows {final with pc := 8} ∧
      ticks ≤ rows*(12*cols+13)+1 := by
  obtain ⟨t,final,he,hpFinal,hCounterFinal,hLimitFinal,hOneFinal,hInv,ht⟩ :=
    countedLoop_execution cropProgram 1410 1400 1412 8 9 25 26 rows (12*cols+11)
      (by decide) (by decide) (by rfl) (by rfl)
      (Invariant rows stride cols source destination original)
      (loop_body rows stride cols source destination original hc hSeparate)
      rows 0 s (by omega) hp hCounter hLimit hOne h
  exact ⟨t,final,he,hpFinal,hInv,by omega⟩

end NLARectangularCropLoop

