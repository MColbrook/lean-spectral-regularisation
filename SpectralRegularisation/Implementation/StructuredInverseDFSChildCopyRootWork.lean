module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyFoldWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSChildCopyRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSChildCopyProgram NLAStructuredInverseDFSChildCopyFold

def childCopyProgram (second : Bool) : Program := chainCode (sources second) 0 (programSize (sources second))++[.halt]

theorem childCopyProgram_length (second : Bool) : (childCopyProgram second).length=133 := by
  simp [childCopyProgram,chainCode_length,programSize,sources,steps,stepSources,
    NLANaturalIndexCode.program_length,arguments,NLARectangularCropRows.cropProgram_length]

theorem childCopyProgram_correct (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (s : MachineState)
    (hp : s.pc=0) (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, execute (childCopyProgram second) ticks s=some final ∧ Halted (childCopyProgram second) final ∧
      final.pc=programSize (sources second) ∧ ticks ≤ copyClock n w ∧
      (∀ step ∈ steps, readRect final.memory (target N n w base step) (rows n w step) (cols n w step) =
        readRect s.memory (source N n w base second step) (rows n w step) (cols n w step)) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < NLAStructuredInverseDFSLayout.childBase N n w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hValues,hCoreF,hCacheF,hm,hiCore,hi,hr⟩ :=
    child_copy_trace N n w base hSize second s hCore hCache
  have hNonempty : sources second ≠ [] := by simp [sources,steps,stepSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources second))
  simp only [List.nil_append,List.length_nil,if_neg hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources second)}
  refine ⟨ticks,final,he,?_,rfl,ht,hValues,?_,hCacheF,hm,hiCore,hi,hr⟩
  · change (childCopyProgram second)[programSize (sources second)]?=some .halt
    rw [childCopyProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
    simp [chainCode_length,programSize]
  · exact ⟨hCoreF.dimension,hCoreF.half,hCoreF.width,hCoreF.base_eq,hCoreF.zero,hCoreF.two⟩

theorem childCopyProgram_in_caller (before after : Program) (stop : Instruction)
    (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (s : MachineState)
    (hp : s.pc=before.length) (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, execute (embedProgram before (childCopyProgram second) after stop) ticks s=some final ∧
      (embedProgram before (childCopyProgram second) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources second) ∧ ticks ≤ copyClock n w ∧
      (∀ step ∈ steps, readRect final.memory (target N n w base step) (rows n w step) (cols n w step) =
        readRect s.memory (source N n w base second step) (rows n w step) (cols n w step)) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < NLAStructuredInverseDFSLayout.childBase N n w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  have hInitial : CoreInputs N n w base initial :=
    ⟨hCore.dimension,hCore.half,hCore.width,hCore.base_eq,hCore.zero,hCore.two⟩
  obtain ⟨ticks,result,he,hh,hpc,ht,hValues,hCoreF,hCacheF,hm,hiCore,hi,hr⟩ :=
    childCopyProgram_correct N n w base hSize second initial rfl hInitial hCache
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (childCopyProgram second) after stop ticks initial result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (childCopyProgram second) after stop result hh,
    congrArg (before.length+·) hpc,ht,hValues,
    ⟨hCoreF.dimension,hCoreF.half,hCoreF.width,hCoreF.base_eq,hCoreF.zero,hCoreF.two⟩,
    hCacheF,hm,hiCore,hi,hr⟩

end NLAStructuredInverseDFSChildCopyRoot
