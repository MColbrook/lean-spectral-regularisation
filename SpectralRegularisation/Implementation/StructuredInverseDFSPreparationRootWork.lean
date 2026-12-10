module

public import SpectralRegularisation.Implementation.StructuredInverseDFSPreparationTraceWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSPreparationRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherCall NLAStructuredInverseDFSGatherSteps NLAStructuredInverseDFSPreparationTrace

def preparationProgram : Program := chainCode preparationSources 0 (programSize preparationSources)++[.halt]

theorem preparationProgram_length : preparationProgram.length = 269 := by
  simp [preparationProgram,chainCode_length,programSize,preparationSources,
    NLAStructuredInverseDFSGatherProgram.sources,NLAStructuredInverseDFSGatherProgram.squareSources,
    NLAStructuredInverseDFSGatherProgram.vectorSources,NLANaturalIndexCode.program_length,layoutArguments,
    NLAStructuredInverseDFSGatherProgram.squareArguments,NLAStructuredInverseDFSGatherProgram.vectorArguments,
    NLARectangularCropRows.cropProgram_length]

/-- ONE fixed code prepares the four ordinary matrix blocks and both strided
V halves. U/node halves are already contiguous in the canonical input prefix. -/
theorem preparationProgram_correct (N n w base : ℕ) (hSize : N = n+n) (s : MachineState)
    (hp : s.pc = 0) (h : CoreInputs N n w base s) :
    ∃ ticks final, execute preparationProgram ticks s = some final ∧ Halted preparationProgram final ∧
      final.pc = programSize preparationSources ∧ ticks ≤ preparationClock n w ∧
      (∀ step ∈ steps, readRect final.memory (stepDestination N n w base step) (stepRows n w step) n =
        stridedRect s.memory (stepSource N n w base step) (stepRows n w step) N n) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < inputEnd N w base ∨ firstBase N n w base ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValues,hCore,hCache,hm,hiCore,hi,hr⟩ := preparation_trace N n w base hSize s h
  have hNonempty : preparationSources ≠ [] := by simp [preparationSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize preparationSources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize preparationSources}
  refine ⟨t,final,he,?_,rfl,ht,hValues,?_,hCache,hm,hiCore,hi,hr⟩
  · change preparationProgram[programSize preparationSources]? = some .halt
    rw [preparationProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
    simp [chainCode_length,programSize]
  · exact ⟨hCore.dimension,hCore.half,hCore.width,hCore.base_eq,hCore.zero,hCore.two⟩

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction)
    (N n w base : ℕ) (hSize : N = n+n) (s : MachineState)
    (hp : s.pc = before.length) (h : CoreInputs N n w base s) :
    ∃ ticks final, execute (embedProgram before preparationProgram after stop) ticks s = some final ∧
      (embedProgram before preparationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize preparationSources ∧ ticks ≤ preparationClock n w ∧
      (∀ step ∈ steps, readRect final.memory (stepDestination N n w base step) (stepRows n w step) n =
        stridedRect s.memory (stepSource N n w base step) (stepRows n w step) N n) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < inputEnd N w base ∨ firstBase N n w base ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : CoreInputs N n w base sourceState :=
    ⟨h.dimension,h.half,h.width,h.base_eq,h.zero,h.two⟩
  obtain ⟨t,result,he,hh,hpc,ht,hValues,hCore,hCache,hm,hiCore,hi,hr⟩ := preparationProgram_correct N n w base hSize sourceState rfl hSource
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before preparationProgram after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,embedProgram_halt_target before preparationProgram after stop result hh,
    congrArg (before.length+·) hpc,ht,hValues,
    ⟨hCore.dimension,hCore.half,hCore.width,hCore.base_eq,hCore.zero,hCore.two⟩,hCache,hm,hiCore,hi,hr⟩

end NLAStructuredInverseDFSPreparationRoot
