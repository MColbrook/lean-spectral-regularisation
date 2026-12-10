module

public import SpectralRegularisation.Implementation.RealWordSubtractWork
public import SpectralRegularisation.Implementation.RectangularCropRootWork
public import SpectralRegularisation.Implementation.RectangularTileGeometryWork

@[expose] public section

noncomputable section
namespace NLARealWordSubtractRect
open Matrix DeterministicSpectralRegularisation NLARealWordSubtract NLARectangularCropRoot

theorem rectangular_values (rows cols left right output : ℕ) (original final : ℕ → ℝ)
    (hWords : ∀ i < 2*rows*cols, final (output+i) = original (left+i)-original (right+i)) :
    readRect final output rows cols = readRect original left rows cols-readRect original right rows cols := by
  funext i j
  have hIndex : cols*i.val+j.val < rows*cols := by
    simpa only [Nat.mul_comm] using NLARectangularTileGeometry.rectangular_index_lt rows cols i.val j.val i.isLt j.isLt
  have hEven := hWords (2*(cols*i.val+j.val)) (by nlinarith only [hIndex])
  have hOdd := hWords (2*(cols*i.val+j.val)+1) (by nlinarith only [hIndex])
  apply Complex.ext
  · simpa only [readRect,Matrix.sub_apply,Complex.sub_re] using hEven
  · simpa only [readRect,Matrix.sub_apply,Complex.sub_im,Nat.add_assoc] using hOdd

theorem subtractProgram_rectangular_correct (rows cols left right output : ℕ) (s : MachineState)
    (hp : s.pc = 0) (hCount : s.indices 0 = 2*rows*cols) (hLeftBase : s.indices 15 = left)
    (hRightBase : s.indices 16 = right) (hOutputBase : s.indices 17 = output)
    (hLeft : output+2*rows*cols ≤ left ∨ left+2*rows*cols ≤ output)
    (hRight : output+2*rows*cols ≤ right ∨ right+2*rows*cols ≤ output) :
    ∃ ticks final, execute subtractProgram ticks s = some final ∧ Halted subtractProgram final ∧
      final.pc = 15 ∧ ticks ≤ 18*rows*cols+7 ∧
      readRect final.memory output rows cols = readRect s.memory left rows cols-readRect s.memory right rows cols ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      final.indices 0 = 2*rows*cols ∧ (∀ i, 7 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpFinal,ht,hWords,hm,hN,hi,hr⟩ :=
    subtractProgram_correct (2*rows*cols) left right output s hp hCount hLeftBase hRightBase hOutputBase hLeft hRight
  exact ⟨t,final,he,hh,hpFinal,by nlinarith,rectangular_values rows cols left right output s.memory final.memory hWords,hm,hN,hi,hr⟩

theorem subtractProgram_rectangular_in_caller (before after : Program) (stop : Instruction)
    (rows cols left right output : ℕ) (s : MachineState)
    (hp : s.pc = before.length) (hCount : s.indices 0 = 2*rows*cols) (hLeftBase : s.indices 15 = left)
    (hRightBase : s.indices 16 = right) (hOutputBase : s.indices 17 = output)
    (hLeft : output+2*rows*cols ≤ left ∨ left+2*rows*cols ≤ output)
    (hRight : output+2*rows*cols ≤ right ∨ right+2*rows*cols ≤ output) :
    ∃ ticks final, execute (embedProgram before subtractProgram after stop) ticks s = some final ∧
      (embedProgram before subtractProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+15 ∧ ticks ≤ 18*rows*cols+7 ∧
      readRect final.memory output rows cols = readRect s.memory left rows cols-readRect s.memory right rows cols ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      final.indices 0 = 2*rows*cols ∧ (∀ i, 7 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hpResult,ht,hValue,hm,hN,hi,hr⟩ :=
    subtractProgram_rectangular_correct rows cols left right output sourceState rfl hCount hLeftBase hRightBase hOutputBase hLeft hRight
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before subtractProgram after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before subtractProgram after stop result hh,
    congrArg (before.length+·) hpResult,ht,hValue,hm,hN,hi,hr⟩

end NLARealWordSubtractRect

