module

public import SpectralRegularisation.Implementation.SkinnyDenseTraceWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLARectangularCropRoot NLASkinnyDenseProgram NLASkinnyDenseTrace

theorem skinnyDenseProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (skinnyDenseProgram scheme).length = programSize (sources scheme)+1 := by
  simp [skinnyDenseProgram,chainCode_length,programSize]

/-- ONE fixed program for every runtime dense n×n array and skinny w×n
array. Setup, all three transposes, the full tiled product and every caller
transfer are actual executed instructions. -/
theorem skinnyDenseProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b output : ℕ) (s : MachineState) (hp : s.pc = 0) (h : Inputs n w a b output s) :
    ∃ ticks final, execute (skinnyDenseProgram scheme) ticks s = some final ∧ Halted (skinnyDenseProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ rootClock q R n w ∧
      readRect final.memory output w n = readRect s.memory b w n*readRect s.memory a n n ∧
      Inputs n w a b output final ∧
      (∀ x, (x < output ∨ output+2*w*n ≤ x) →
        (x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValue,hInputs,hm,hi,hr⟩ := skinnyDense_trace scheme hq n w a b output s h
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hValue,
    ⟨hInputs.n_eq,hInputs.w_eq,hInputs.left_eq,hInputs.right_eq,hInputs.output_eq⟩,hm,hi,hr⟩
  change (skinnyDenseProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [skinnyDenseProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem skinnyDenseProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n w a b output : ℕ) (s : MachineState)
    (hp : s.pc = before.length) (h : Inputs n w a b output s) :
    ∃ ticks final, execute (embedProgram before (skinnyDenseProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (skinnyDenseProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (sources scheme) ∧ ticks ≤ rootClock q R n w ∧
      readRect final.memory output w n = readRect s.memory b w n*readRect s.memory a n n ∧
      Inputs n w a b output final ∧
      (∀ x, (x < output ∨ output+2*w*n ≤ x) →
        (x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : Inputs n w a b output sourceState := ⟨h.n_eq,h.w_eq,h.left_eq,h.right_eq,h.output_eq⟩
  obtain ⟨t,result,he,hh,hpResult,ht,hValue,hInputs,hm,hi,hr⟩ := skinnyDenseProgram_correct scheme hq n w a b output sourceState rfl hSource
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (skinnyDenseProgram scheme) after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before (skinnyDenseProgram scheme) after stop result hh,
    congrArg (before.length+·) hpResult,ht,hValue,
    ⟨hInputs.n_eq,hInputs.w_eq,hInputs.left_eq,hInputs.right_eq,hInputs.output_eq⟩,hm,hi,hr⟩

end NLASkinnyDenseRoot

