module

public import SpectralRegularisation.Implementation.VectorNormalizationFirstWork
public import SpectralRegularisation.Implementation.VectorNormalizationSecondWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorNormalizationProgram NLAVectorNormalizationAlgebra
open NLAVectorSquaredSumProgram NLAVectorComponentMax

structure Result (count source stride destination : ℕ)
    (initial final : MachineState) : Prop where
  countWord : final.indices 59000 = count
  destinationWord : final.indices 59600 = destination
  selected_maximum : final.registers 70 = |maximum count stride source initial.memory|
  first_positive : 0 < final.registers 70
  second_positive : 0 < final.registers 78
  scale_positive : 0 < final.registers 70*final.registers 78
  words : ∀ i < count, readComplex final.memory destination i =
    readComplex initial.memory source (stride*i)/
      ((final.registers 70*final.registers 78:ℝ):ℂ)
  squared_window : (64/81:ℝ) ≤ value count 1 destination final.memory ∧
    value count 1 destination final.memory ≤ 1
  norm_window : (8/9:ℝ) ≤ Real.sqrt (value count 1 destination final.memory) ∧
    Real.sqrt (value count 1 destination final.memory) ≤ 1
  memory : ∀ a, a < destination ∨ destination+2*count ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i, 59700 ≤ i → final.indices i = initial.indices i
  reals : ∀ i, 79 ≤ i → final.registers i = initial.registers i

/-- Full actual positive-vector normalization. The source-nonzero premise is explicit.
The dyadic proof bound is dimension-only; no range exponent is a runtime input. -/
theorem normalizationProgram_correct (count source stride destination : ℕ)
    (initial : MachineState) (hp : initial.pc = 0)
    (hc : initial.indices 59000 = count) (hs : initial.indices 59001 = source)
    (hstride : initial.indices 59002 = stride) (hdest : initial.indices 59600 = destination)
    (hStride : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination)
    (hPositive : 0 < value count stride source initial.memory) :
    ∃ ticks final, execute normalizationProgram ticks initial = some final ∧
      Halted normalizationProgram final ∧ final.pc = address 12 ∧
      ticks ≤ clock count ∧ Result count source stride destination initial final := by
  have hp0 : initial.pc = address 0 := by simpa [address] using hp
  obtain ⟨tf,mid,hef,hcf,hdf⟩ := NLAVectorNormalizationFirst.first_execute
    count source stride destination initial hp0 hc hs hstride hdest hStride hSeparate hPositive
  obtain ⟨ts,final,hes,hcs,hds⟩ := NLAVectorNormalizationSecond.second_execute
    count destination mid hdf.pc hdf.countWord hdf.destinationWord hdf.zero
      hdf.calibration.1 hdf.calibration.2
  have hpos : 0 < final.registers 70 := by
    rw [hds.selected_preserved]
    exact hdf.positive
  have hex := NLAScalarTrialSelector.execute_trans normalizationProgram tf ts initial mid final hef hes
  refine ⟨tf+ts,final,hex,program_halted final hds.pc,hds.pc,?_,?_⟩
  · unfold clock
    omega
  · refine ⟨hds.countWord,hds.destinationWord,
      hds.selected_preserved.trans hdf.maximumWord,hpos,hds.estimate_positive,
      mul_pos hpos hds.estimate_positive,?_,hds.squared_window,
      sqrt_window _ hds.squared_window.1 hds.squared_window.2,?_,?_,?_⟩
    · intro i hi
      rw [hds.words i hi,hdf.words i hi,hds.selected_preserved,Complex.ofReal_mul,div_div]
    · intro a ha
      exact (hds.memory a ha).trans (hdf.memory a ha)
    · intro i hi
      exact (hds.indices i hi).trans (hdf.indices i hi)
    · intro i hi
      exact (hds.reals i hi).trans (hdf.reals i hi)

theorem normalizationProgram_in_caller (before after : Program) (stop : Instruction)
    (count source stride destination : ℕ) (initial : MachineState)
    (hp : initial.pc = before.length)
    (hc : initial.indices 59000 = count) (hs : initial.indices 59001 = source)
    (hstride : initial.indices 59002 = stride) (hdest : initial.indices 59600 = destination)
    (hStride : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination)
    (hPositive : 0 < value count stride source initial.memory) :
    ∃ ticks final,
      execute (embedProgram before normalizationProgram after stop) ticks initial = some final ∧
      (embedProgram before normalizationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address 12 ∧ ticks ≤ clock count ∧
      Result count source stride destination initial final := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨ticks,raw,hex,hh,hpraw,hclock,hd⟩ := normalizationProgram_correct
    count source stride destination start rfl hc hs hstride hdest hStride hSeparate hPositive
  have hstart : relocateState before.length start = initial := by
    change {initial with pc:=before.length+0} = initial
    rw [Nat.add_zero,←hp]
  have he := embedProgram_execute before normalizationProgram after stop ticks start raw hex
  rw [hstart] at he
  refine ⟨ticks,relocateState before.length raw,he,
    embedProgram_halt_target before normalizationProgram after stop raw hh,?_,hclock,?_⟩
  · simpa only [relocateState] using congrArg (before.length+·) hpraw
  · exact ⟨hd.countWord,hd.destinationWord,hd.selected_maximum,hd.first_positive,
      hd.second_positive,hd.scale_positive,hd.words,hd.squared_window,hd.norm_window,
      hd.memory,hd.indices,hd.reals⟩

end NLAVectorNormalizationRoot
end
