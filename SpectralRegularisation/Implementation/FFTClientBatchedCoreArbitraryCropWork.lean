module

/- Attributed source port of BatchedCoreArbitraryCropWork; original pinned source SHA256 13eda84c54a2dda2b6c4adccd8a821b9f3ab82cf63493dad90b26c9a29f7bf63. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryCrop
open DeterministicSpectralRegularisation NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowCoefficient

def cropPanel (rows count keep drop source output : ℕ) : Layout :=
  {outRows:=rows,sourceRows:=rows,sourceCols:=1,sourceCount:=keep,outCount:=keep,
    rowStart:=0,colStart:=0,rowStride:=count,colStride:=0,rowCap:=rows*count,
    outCols:=1,shift:=0,source:=source+2*drop,output:=output}

theorem available_eq (rows count keep drop source output row : ℕ)
    (hr : row<rows) (hk : keep ≤ count) :
    available (cropPanel rows count keep drop source output) row=keep := by
  have h:=Nat.mul_le_mul_right count (show row+1 ≤ rows by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  simp only [available,cropPanel,Nat.zero_add]
  exact Nat.min_eq_left (by omega)

theorem cropped_coefficient (rows count keep drop source output : ℕ)
    (initial memory : ℕ → ℝ) (hk : keep ≤ count)
    (hc : Completed (cropPanel rows count keep drop source output) memory initial rows)
    (row k : ℕ) (hr : row<rows) (hK : k<keep) :
    NLAPolynomialDegree.readComplex memory output (row*keep+k)=
      NLAPolynomialDegree.readComplex initial source (row*count+(drop+k)) := by
  have he:=NLABatchedPolynomialWindowCoefficient.completed_coefficient
    (cropPanel rows count keep drop source output) memory initial rows row k hc hr hK
  have ha:=available_eq rows count keep drop source output row hr hk
  simp only [show (cropPanel rows count keep drop source output).outCols=1 from rfl,
    Nat.div_one,Nat.mod_one] at he
  unfold expectedCoefficient at he
  rw [ha] at he
  simp only [cropPanel,Nat.zero_add,Nat.add_zero,Nat.sub_zero] at he
  rw [if_pos (show row<rows ∧ 0<1 ∧ 0 ≤ k ∧ k<keep by omega)] at he
  unfold NLAPolynomialDegree.readComplex
  convert he using 1 <;>
    simp only [outputCursor,sourceCursor,rowBase,cropPanel,Nat.zero_add,Nat.zero_mul,Nat.add_zero] <;>
    congr 1 <;> ring

theorem cropProgram_correct (rows count keep drop source output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hi : Inputs (cropPanel rows count keep drop source output) s)
    (hCount : keep ≤ count)
    (hBefore : source+2*drop+2*(rows*count+keep) ≤ output) :
    ∃ ticks t,execute NLABatchedPolynomialWindowProgram.panelProgram ticks s=some t ∧
      Halted NLABatchedPolynomialWindowProgram.panelProgram t ∧
      ticks ≤ rows*(20*keep+41)+42 ∧
      t.indices 15=output ∧ t.indices 16=output+2*keep*rows ∧
      t.indices 0=rows ∧ t.indices 2=keep ∧
      (∀ row<rows,∀ k<keep,NLAPolynomialDegree.readComplex t.memory output (row*keep+k)=
        NLAPolynomialDegree.readComplex s.memory source (row*count+(drop+k))) ∧
      (∀ z,z<output ∨ output+2*keep*rows ≤ z → t.memory z=s.memory z) ∧
      (∀ i,12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,_pt,ct,completed,h0,_h1,h2,h15,h16,mt,it,rt⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct
      (cropPanel rows count keep drop source output) s hp hi
      (by simpa only [cropPanel,Nat.mul_zero,Nat.add_zero] using hBefore)
      (by simp only [cropPanel,Nat.zero_add,le_refl])
  refine ⟨ticks,t,et,ht,?_,h15,?_,h0,h2,?_,?_,it,rt⟩
  · simpa only [cropPanel,Nat.mul_one,show 8*keep+12*keep=20*keep by omega] using ct
  · simpa only [outputCursor,cropPanel,Nat.mul_one,Nat.mul_comm rows (2*keep)] using h16
  · intro row hr k hk
    apply cropped_coefficient rows count keep drop source output s.memory t.memory hCount
      (by simpa only [cropPanel,Nat.mul_one] using completed) row k hr hk
  · simpa only [cropPanel,Nat.mul_one] using mt

end NLAFFTClientBatchedCoreArbitraryCrop
