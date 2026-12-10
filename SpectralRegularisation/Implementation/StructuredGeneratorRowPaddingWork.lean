module

public import SpectralRegularisation.Implementation.StructuredWordPaddingRootWork
public import SpectralRegularisation.Implementation.StructuredInverseGeneratorPaddingWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorRowPadding
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInversePaddingDisplacement NLAStructuredInverseGeneratorPadding
  NLAStructuredWordPaddingProgram NLAStructuredWordPaddingRoot

theorem row_values (n N w source output : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ)
    (hOld : ∀ j<2*n*w, after (output+j)=before (source+j))
    (hZero : ∀ j<2*N*w-2*n*w, after (output+2*n*w+j)=0) :
    readRect after output N w=paddedU n N w hN (readRect before source n w) := by
  apply word_padding_generator n N w source output hN before after
  intro k hk
  by_cases h : k<2*n*w
  · rw [if_pos h];exact hOld k h
  · rw [if_neg h]
    have hz := hZero (k-2*n*w) (by omega)
    have hAddress : output+2*n*w+(k-2*n*w)=output+k := by omega
    rw [hAddress] at hz
    exact hz

theorem row_clock (n N w : ℕ) (hN : n ≤ N) :
    6*(2*n*w)+4*(2*N*w-2*n*w)+22 ≤ 12*N*w+22 := by
  have hWords : 2*n*w ≤ 2*N*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 hN)
  have hSum := Nat.sub_add_cancel hWords
  nlinarith

/-- The SAME fixed31-entry ordinary copy/zero program materializes a row-padded
complex generator, with a derived linear-in-word-count clock. -/
theorem rowPadding_correct (n N w source output : ℕ) (hN : n ≤ N) (s : MachineState) (hpc : s.pc=0)
    (h : Inputs (2*n*w) (2*N*w) source output s) (hSeparate : source+2*n*w ≤ output) :
    ∃ ticks final, execute padProgram ticks s=some final ∧ Halted padProgram final ∧ final.pc=30 ∧
      ticks ≤ 12*N*w+22 ∧
      readRect final.memory output N w=paddedU n N w hN (readRect s.memory source n w) ∧
      (∀ x, x<output ∨ output+2*N*w ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  have hWords : 2*n*w ≤ 2*N*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 hN)
  obtain ⟨ticks,final,he,hh,hp,ht,hOld,hZero,hm,hi,hr⟩ :=
    padProgram_correct (2*n*w) (2*N*w) source output hWords s hpc h hSeparate
  exact ⟨ticks,final,he,hh,hp,ht.trans (row_clock n N w hN),
    row_values n N w source output hN s.memory final.memory hOld hZero,hm,hi,hr⟩

theorem rowPadding_in_caller (before after : Program) (stop : Instruction)
    (n N w source output : ℕ) (hN : n ≤ N) (s : MachineState) (hpc : s.pc=before.length)
    (h : Inputs (2*n*w) (2*N*w) source output s) (hSeparate : source+2*n*w ≤ output) :
    ∃ ticks final, execute (embedProgram before padProgram after stop) ticks s=some final ∧
      (embedProgram before padProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+30 ∧
      ticks ≤ 12*N*w+22 ∧
      readRect final.memory output N w=paddedU n N w hN (readRect s.memory source n w) ∧
      (∀ x, x<output ∨ output+2*N*w ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  have hWords : 2*n*w ≤ 2*N*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 hN)
  obtain ⟨ticks,final,he,hh,hp,ht,hOld,hZero,hm,hi,hr⟩ :=
    padProgram_in_caller before after stop (2*n*w) (2*N*w) source output hWords s hpc h hSeparate
  exact ⟨ticks,final,he,hh,hp,ht.trans (row_clock n N w hN),
    row_values n N w source output hN s.memory final.memory hOld hZero,hm,hi,hr⟩

end NLAStructuredGeneratorRowPadding

