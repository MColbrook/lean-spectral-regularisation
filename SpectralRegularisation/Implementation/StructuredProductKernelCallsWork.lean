module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductKernelCalls
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot

/-- Compiler lemma only: the concrete callers below discharge its execution
and halt premises with complete checked kernel traces. Every argument write
and both fetched continuation instructions are charged. -/
theorem arguments_kernel_trace (args : List Assignment) (kernel : Program) (s final : MachineState)
    (t : ℕ) (he : execute kernel t {run args {s with pc := 0} with pc := 0} = some final)
    (hh : Halted kernel final) :
    ChainExecution [program args,kernel] s (args.length+t+2) final := by
  obtain ⟨heArgs,hhArgs,hpcArgs⟩ := program_correct args {s with pc := 0} rfl
  have hTail := ChainExecution.cons kernel [] (run args {s with pc := 0}) final final
    t 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program args) [kernel] s (run args {s with pc := 0}) final
    args.length (t+1+0) heArgs hhArgs hTail
  convert hAll using 1 <;> omega

theorem dense_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (n w a b output : ℕ) (s : MachineState)
    (hArgs : NLADenseSkinnySetup.RawInputs n w a b output (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 3000 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLADenseSkinnyProgram.denseSkinnyProgram scheme] s ticks final ∧
      ticks ≤ NLADenseSkinnyRoot.rootClock q R n w+args.length+2 ∧
      readRect final.memory output n w = readRect s.memory a n n*readRect s.memory b n w ∧
      (∀ x, (x < output ∨ output+2*n*w ≤ x) →
        (x < NLADenseSkinnySetup.freshBase n w a b output ∨
          NLADenseSkinnyGridInvariant.workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3000 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  have hRaw : NLADenseSkinnySetup.RawInputs n w a b output {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.left_eq,hArgs.right_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hRawFinal,hm,hi,hr⟩ :=
    NLADenseSkinnyRoot.denseSkinnyProgram_correct scheme hq n w a b output {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs,NLASkinnyDenseSetup.readDense_eq_readRect,
    NLASkinnyDenseSetup.readSkinny_eq_readRect,NLASkinnyDenseSetup.readSkinny_eq_readRect] at hValue
  refine ⟨args.length+t+2,final,arguments_kernel_trace args _ s final t he hh,by omega,hValue,?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem skinny_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (n w a b output : ℕ) (s : MachineState)
    (hArgs : NLASkinnyDenseProgram.Inputs n w a b output (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 3000 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLASkinnyDenseProgram.skinnyDenseProgram scheme] s ticks final ∧
      ticks ≤ NLASkinnyDenseProgram.rootClock q R n w+args.length+2 ∧
      readRect final.memory output w n = readRect s.memory b w n*readRect s.memory a n n ∧
      (∀ x, (x < output ∨ output+2*w*n ≤ x) →
        (x < NLASkinnyDenseProgram.freshBase n w a b output ∨
          NLASkinnyDenseProgram.workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3000 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  have hRaw : NLASkinnyDenseProgram.Inputs n w a b output {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.left_eq,hArgs.right_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hRawFinal,hm,hi,hr⟩ :=
    NLASkinnyDenseRoot.skinnyDenseProgram_correct scheme hq n w a b output {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  refine ⟨args.length+t+2,final,arguments_kernel_trace args _ s final t he hh,by omega,hValue,?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem thin_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (n w a b output : ℕ) (s : MachineState)
    (hArgs : NLAUniformThinProductSetup.RawInputs n w a b output (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 3000 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLAUniformThinProductProgram.thinProductProgram scheme] s ticks final ∧
      ticks ≤ NLAUniformThinProductRoot.rootClock q R n w+args.length+2 ∧
      readRect final.memory output n n = readRect s.memory a n w*readRect s.memory b w n ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < NLAUniformThinProductSetup.freshBase n w a b output ∨
          NLAUniformThinProductGridInvariant.workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3000 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  have hRaw : NLAUniformThinProductSetup.RawInputs n w a b output {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.left_eq,hArgs.right_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hRawFinal,hm,hi,hr⟩ :=
    NLAUniformThinProductRoot.thinProductProgram_correct scheme hq n w a b output {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs,NLAThinNodeMaterializeThinCall.readMatrix_eq_readRect,
    NLAThinNodeMaterializeThinCall.readLeft_eq_readRect,NLAThinNodeMaterializeThinCall.readRight_eq_readRect] at hValue
  refine ⟨args.length+t+2,final,arguments_kernel_trace args _ s final t he hh,by omega,hValue,?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem addition_call (args : List Assignment) (n a b output : ℕ) (s : MachineState)
    (hArgs : (run args {s with pc := 0}).indices 0 = 2*n*n ∧
      (run args {s with pc := 0}).indices 15 = a ∧
      (run args {s with pc := 0}).indices 16 = b ∧
      (run args {s with pc := 0}).indices 17 = output)
    (hArgsFrame : ∀ i, 3000 ≤ i → (run args {s with pc := 0}).indices i = s.indices i)
    (hA : output+2*n*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n*n ≤ b ∨ b+2*n*n ≤ output) :
    ∃ ticks final, ChainExecution [program args,NLARealWordAdd.addProgram] s ticks final ∧
      ticks ≤ 18*n*n+args.length+9 ∧
      readRect final.memory output n n = readRect s.memory a n n+readRect s.memory b n n ∧
      (∀ x, x < output ∨ output+2*n*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3000 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hm,hCount,hi,hr⟩ :=
    NLARealWordAddRect.addProgram_rectangular_correct n n a b output {ready with pc := 0} rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2 hA hB
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  refine ⟨args.length+t+2,final,arguments_kernel_trace args _ s final t he hh,by omega,hValue,?_,?_,?_⟩
  · intro x ho;exact (hm x ho).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

end NLAStructuredProductKernelCalls
