module

public import SpectralRegularisation.Implementation.ComplexDiskFilterRowsWork
public import SpectralRegularisation.Implementation.ComplexDiskFilterAlgebraWork

@[expose] public section

/-! AI stable compacted-prefix invariant. Input reads are derived from the
actual output-prefix frame and whole-buffer separation, not assumed per row. -/
noncomputable section
namespace NLAComplexDiskFilterInvariant
open DeterministicSpectralRegularisation NLAComplexDiskFilterProgram
open NLAComplexDiskFilterRows NLAComplexDiskFilterAlgebra NLAComplexDiskFilterMemory

structure ScanInv (B O : ℕ) (value : ℕ → ℂ) (Y : ℂ) (t : ℝ)
    (original registers : ℕ → ℝ) (i : ℕ) (s : MachineState) : Prop where
  readPointer : s.indices 5=B+2*i
  writePointer : s.indices 6=O+2*(retained value Y t i).length
  count : s.indices 1=(retained value Y t i).length
  two : s.indices 4=2
  threshold : s.registers 7=t*t
  centre_re : s.registers 8=Y.re
  centre_im : s.registers 9=Y.im
  words : Words s.memory O (retained value Y t i)
  outside : ∀ a, a∉Set.Ico O (O+2*(retained value Y t i).length) → s.memory a=original a
  highReals : ∀ r, 8≤r → s.registers r=registers r

theorem inv_pc (B O : ℕ) (value : ℕ → ℂ) (Y : ℂ) (t : ℝ)
    (original registers : ℕ → ℝ) (i : ℕ) (s : MachineState) (pc : ℕ)
    (h : ScanInv B O value Y t original registers i s) :
    ScanInv B O value Y t original registers i {s with pc:=pc} :=
  ⟨h.readPointer,h.writePointer,h.count,h.two,h.threshold,h.centre_re,h.centre_im,h.words,h.outside,h.highReals⟩

theorem inv_source_read (N B O : ℕ) (value : ℕ → ℂ) (Y : ℂ) (t : ℝ)
    (original registers : ℕ → ℝ) (i : ℕ) (s : MachineState)
    (h : ScanInv B O value Y t original registers i s) (hi : i<N)
    (hSep : Disjoint (Set.Ico B (B+2*N)) (Set.Ico O (O+2*N)))
    (hOriginal : ∀ j<N, original (B+2*j)=(value j).re ∧ original (B+2*j+1)=(value j).im) :
    s.memory (s.indices 5)=(value i).re ∧ s.memory (s.indices 5+1)=(value i).im := by
  have hk:=retained_length_le value Y t i
  have outsideSource (a : ℕ) (ha : a∈Set.Ico B (B+2*N)) :
      a∉Set.Ico O (O+2*(retained value Y t i).length) := by
    intro hOut
    have hOutN : a∈Set.Ico O (O+2*N) := by simp only [Set.mem_Ico] at *; omega
    exact Set.disjoint_left.mp hSep ha hOutN
  have hr : B+2*i∉Set.Ico O (O+2*(retained value Y t i).length) :=
    outsideSource _ (by simp only [Set.mem_Ico]; omega)
  have him : B+2*i+1∉Set.Ico O (O+2*(retained value Y t i).length) :=
    outsideSource _ (by simp only [Set.mem_Ico]; omega)
  rw [h.readPointer,h.outside _ hr,h.outside _ him]
  exact hOriginal i hi

theorem rowComplete_inv (B O : ℕ) (value : ℕ → ℂ) (Y : ℂ) (t : ℝ)
    (original registers : ℕ → ℝ) (i : ℕ) (s : MachineState)
    (h : ScanInv B O value Y t original registers i s) :
    ScanInv B O value Y t original registers (i+1)
      (countedLoopBump (rowComplete s (value i)) 2 3 7) := by
  let u:=countedLoopBump (rowComplete s (value i)) 2 3 7
  have hC : centre s=Y := by apply Complex.ext <;> simp [centre,h.centre_re,h.centre_im]
  have hRead : u.indices 5=B+2*(i+1) := by
    change (rowComplete s (value i)).indices 5=B+2*(i+1)
    rw [rowComplete_read_pointer,h.readPointer]
    omega
  have hTwo : u.indices 4=2 := by
    change (rowComplete s (value i)).indices 4=2
    rw [rowComplete_indices_outside _ _ 4 (by decide) (by decide) (by decide) (by decide)]
    exact h.two
  have hThreshold : u.registers 7=t*t := (rowComplete_threshold s (value i)).trans h.threshold
  have hRe : u.registers 8=Y.re := (rowComplete_high_reals s (value i) 8 (by omega)).trans h.centre_re
  have hIm : u.registers 9=Y.im := (rowComplete_high_reals s (value i) 9 (by omega)).trans h.centre_im
  have hHigh : ∀ r, 8≤r → u.registers r=registers r := by
    intro r hr
    exact (rowComplete_high_reals s (value i) r hr).trans (h.highReals r hr)
  have hCount:=rowComplete_count s (value i)
  have hWrite:=rowComplete_write_pointer s (value i)
  have hMemory:=rowComplete_memory s (value i)
  rw [hC,h.threshold,h.count] at hCount
  rw [hC,h.threshold,h.writePointer] at hWrite
  rw [hC,h.threshold,h.writePointer] at hMemory
  by_cases hKeep : Complex.normSq (value i-Y)≤t*t
  · have hList : retained value Y t (i+1)=retained value Y t i++[value i] := by simp [retained,hKeep]
    refine ⟨hRead,?_,?_,hTwo,hThreshold,hRe,hIm,?_,?_,hHigh⟩
    · change (rowComplete s (value i)).indices 6=O+2*(retained value Y t (i+1)).length
      rw [hWrite,ite_eq_left hKeep,hList,List.length_append,List.length_singleton]
      omega
    · change (rowComplete s (value i)).indices 1=(retained value Y t (i+1)).length
      simpa only [hList,List.length_append,List.length_singleton,ite_eq_left hKeep] using hCount
    · change Words (rowComplete s (value i)).memory O (retained value Y t (i+1))
      rw [hMemory,ite_eq_left hKeep,hList]
      exact words_writePair_append _ _ _ h.words (value i)
    · change ∀ a, a∉Set.Ico O (O+2*(retained value Y t (i+1)).length) → (rowComplete s (value i)).memory a=original a
      rw [hMemory,ite_eq_left hKeep,hList]
      simp only [List.length_append,List.length_singleton]
      exact outside_writePair_append original s.memory O _ (value i) h.outside
  · have hList : retained value Y t (i+1)=retained value Y t i := by simp [retained,hKeep]
    refine ⟨hRead,?_,?_,hTwo,hThreshold,hRe,hIm,?_,?_,hHigh⟩
    · change (rowComplete s (value i)).indices 6=O+2*(retained value Y t (i+1)).length
      simpa only [hList,ite_eq_right hKeep,Nat.add_zero] using hWrite
    · change (rowComplete s (value i)).indices 1=(retained value Y t (i+1)).length
      simpa only [hList,ite_eq_right hKeep,Nat.add_zero] using hCount
    · change Words (rowComplete s (value i)).memory O (retained value Y t (i+1))
      rw [hMemory,ite_eq_right hKeep,hList]
      exact h.words
    · change ∀ a, a∉Set.Ico O (O+2*(retained value Y t (i+1)).length) → (rowComplete s (value i)).memory a=original a
      rw [hMemory,ite_eq_right hKeep,hList]
      exact h.outside

end NLAComplexDiskFilterInvariant
end
