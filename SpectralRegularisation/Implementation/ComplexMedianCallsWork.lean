module

public import SpectralRegularisation.Implementation.ComplexMedianProgramWork

@[expose] public section

/-! Actual subprogram calls inside the single fixed median program. Reuses
the checked embedding theorem, projector, integer half-index computation and
ordinary-array sorter. Each caller endpoint retains the real return PC. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLAComplexMedianCalls
open DeterministicSpectralRegularisation NLAComplexMedianProgram
  NLAComplexProjectionMemory NLARealMergeMemory

theorem execute_in_median (before body after : Program) (stop : Instruction)
    (hProgram : medianProgram=embedProgram before body after stop)
    (ticks : ℕ) (s result : MachineState) (hpc : s.pc=before.length)
    (he : execute body ticks {s with pc:=0}=some result) :
    execute medianProgram ticks s=some (relocateState before.length result) := by
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  rw [hProgram,←hStart]
  exact embedProgram_execute before body after stop ticks {s with pc:=0} result he

theorem project_call (source arena : ℕ) (xs : List ℂ) (s : MachineState)
    (hpc : s.pc=9) (hN : s.indices 0=xs.length) (hS : s.indices 15=source)
    (hR : s.indices 16=arena) (hI : s.indices 17=arena+2*xs.length)
    (hRead : ReadsComplex s.memory source xs) (hFresh : source+2*xs.length ≤ arena) :
    ∃ ticks final, execute medianProgram ticks s=some final ∧ final.pc=24 ∧
      final.indices 0=xs.length ∧ Reads final.memory arena (xs.map Complex.re) ∧
      Reads final.memory (arena+2*xs.length) (xs.map Complex.im) ∧
      ReadsComplex final.memory source xs ∧
      (∀ x, (x < arena ∨ arena+xs.length ≤ x) →
        (x < arena+2*xs.length ∨ arena+2*xs.length+xs.length ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 10*xs.length+6 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,_,hpcR,hNF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩:=
    NLAComplexProjectionRoot.projectProgram_correct source arena (arena+2*xs.length) xs initial rfl
      hN hS hR hI hRead (Or.inr hFresh) (Or.inr (by omega)) (Or.inl (by omega))
  have hLength : (medianProgram.take 9).length=9 := rfl
  have hTrace:=execute_in_median (medianProgram.take 9) NLAComplexProjectionMachine.projectProgram
    (medianProgram.drop 25) (.indexAdd 0 5100 5109 25) project_embedding ticks s result
    (by rw [hLength];exact hpc) he
  rw [hLength] at hTrace
  refine ⟨ticks,relocateState 9 result,hTrace,?_,hNF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩
  change 9+result.pc=24
  omega

theorem half_halted_pc (s : MachineState) (hh : Halted NLAHalfIndexMachine.halfProgram s) : s.pc=8 := by
  have hBound : s.pc < 9 := by
    have h:= (List.getElem?_eq_some_iff.mp hh).1
    simpa only [NLAHalfIndexMachine.halfProgram_length] using h
  have hFinite : ∀ i : Fin 9, NLAHalfIndexMachine.halfProgram[i.val]?=some .halt → i.val=8 := by decide
  exact hFinite ⟨s.pc,hBound⟩ hh

theorem half_call (n : ℕ) (s : MachineState) (hpc : s.pc=25) (hN : s.indices 0=n) :
    ∃ ticks final, execute medianProgram ticks s=some final ∧ final.pc=33 ∧
      final.indices 1=n/2 ∧ final.indices 0=n ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧ ticks ≤ 2*n+6 := by
  obtain ⟨ticks,result,he,hh,hHalf,hNF,hMem,hReal,hIndex,ht⟩:=
    NLAHalfIndexMachine.halfProgram_correct n {s with pc:=0} rfl hN
  have hLength : (medianProgram.take 25).length=25 := rfl
  have hTrace:=execute_in_median (medianProgram.take 25) NLAHalfIndexMachine.halfProgram
    (medianProgram.drop 34) (.indexAdd 5106 1 5109 34) half_embedding ticks s result
    (by rw [hLength];exact hpc) he
  rw [hLength] at hTrace
  refine ⟨ticks,relocateState 25 result,hTrace,?_,hHalf,hNF,hMem,hReal,hIndex,ht⟩
  change 25+result.pc=33
  have hp:=half_halted_pc result hh
  omega

theorem sort_call (offset : ℕ) (hOffset : offset=37 ∨ offset=93)
    (source destination : ℕ) (xs : List ℝ) (s : MachineState) (hpc : s.pc=offset)
    (hN : s.indices 0=xs.length) (hS : s.indices 15=source) (hD : s.indices 16=destination)
    (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute medianProgram ticks s=some final ∧ final.pc=offset+52 ∧
      Reads final.memory (final.indices 5002) (xs.mergeSort (fun u v => decide (u ≤ v))) ∧
      (final.indices 5002=source ∨ final.indices 5002=destination) ∧
      (∀ x, (x < source ∨ source+xs.length ≤ x) →
        (x < destination ∨ destination+xs.length ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, ((20 ≤ i ∧ i < 5000) ∨ 5017 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ Nat.clog 2 xs.length*(36*xs.length+7)+7 := by
  let stop : Instruction:=if offset=37 then .indexAdd 5107 5002 5109 90 else .indexAdd 2 5107 5106 146
  have hEmbed : medianProgram=embedProgram (medianProgram.take offset) NLARealMergeSortProgram.sortProgram
      (medianProgram.drop (offset+53)) stop := by
    rcases hOffset with rfl|rfl
    · exact real_sort_embedding
    · exact imag_sort_embedding
  obtain ⟨ticks,result,he,_,hpcR,hReadF,hPtr,hOut,hIndex,hReal,ht⟩:=
    NLARealMergeSortRoot.sortProgram_correct source destination xs {s with pc:=0} rfl hN hS hD hRead hSeparate
  have hLength : (medianProgram.take offset).length=offset := by
    rw [List.length_take,medianProgram_length]
    exact Nat.min_eq_left (by rcases hOffset with h|h <;> omega)
  have hTrace:=execute_in_median (medianProgram.take offset) NLARealMergeSortProgram.sortProgram
    (medianProgram.drop (offset+53)) stop hEmbed ticks s result (by rw [hLength];exact hpc) he
  rw [hLength] at hTrace
  refine ⟨ticks,relocateState offset result,hTrace,?_,hReadF,hPtr,hOut,hIndex,hReal,ht⟩
  change offset+result.pc=offset+52
  rw [hpcR]

end NLAComplexMedianCalls
end
