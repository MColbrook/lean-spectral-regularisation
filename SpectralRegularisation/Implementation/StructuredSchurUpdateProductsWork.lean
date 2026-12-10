module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateProducts
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
open NLASkinnyDenseSetup (readDense_eq_readRect readSkinny_eq_readRect)

/-- Charged fixed argument assignments plus the actual dense/thin product.
The argument premises are Nat register equalities, never supplied matrix
values, execution traces or cost bounds. -/
theorem dense_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (a b output : ℕ) (d : Data) (s : MachineState) (h : Caches d s)
    (hArgs : NLADenseSkinnySetup.RawInputs d.n d.w a b output (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 1850 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLADenseSkinnyProgram.denseSkinnyProgram scheme] s ticks final ∧
      ticks ≤ NLADenseSkinnyRoot.rootClock q R d.n d.w+args.length+2 ∧
      readRect final.memory output d.n d.w = readRect s.memory a d.n d.n*readRect s.memory b d.n d.w ∧
      Caches d final ∧
      (∀ x, (x < output ∨ output+2*d.n*d.w ≤ x) →
        (x < NLADenseSkinnySetup.freshBase d.n d.w a b output ∨
          NLADenseSkinnyGridInvariant.workspaceEnd q R d.n d.w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1850 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hReady : Caches d ready := Caches.transfer d h (by intro i hlo hhi;exact hArgsFrame i hlo)
  have hRaw : NLADenseSkinnySetup.RawInputs d.n d.w a b output {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.left_eq,hArgs.right_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hp,ht,hValue,hInputs,hm,hi,hr⟩ :=
    NLADenseSkinnyRoot.denseSkinnyProgram_correct scheme hq d.n d.w a b output {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs,readDense_eq_readRect,readSkinny_eq_readRect,readSkinny_eq_readRect] at hValue
  have tailTrace := ChainExecution.cons (NLADenseSkinnyProgram.denseSkinnyProgram scheme) [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer d hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem skinny_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (a b output : ℕ) (d : Data) (s : MachineState) (h : Caches d s)
    (hArgs : NLASkinnyDenseProgram.Inputs d.n d.w a b output (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 1850 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLASkinnyDenseProgram.skinnyDenseProgram scheme] s ticks final ∧
      ticks ≤ NLASkinnyDenseProgram.rootClock q R d.n d.w+args.length+2 ∧
      readRect final.memory output d.w d.n = readRect s.memory b d.w d.n*readRect s.memory a d.n d.n ∧
      Caches d final ∧
      (∀ x, (x < output ∨ output+2*d.w*d.n ≤ x) →
        (x < NLASkinnyDenseProgram.freshBase d.n d.w a b output ∨
          NLASkinnyDenseProgram.workspaceEnd q R d.n d.w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1850 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hReady : Caches d ready := Caches.transfer d h (by intro i hlo hhi;exact hArgsFrame i hlo)
  have hRaw : NLASkinnyDenseProgram.Inputs d.n d.w a b output {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.left_eq,hArgs.right_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hp,ht,hValue,hInputs,hm,hi,hr⟩ :=
    NLASkinnyDenseRoot.skinnyDenseProgram_correct scheme hq d.n d.w a b output {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  have tailTrace := ChainExecution.cons (NLASkinnyDenseProgram.skinnyDenseProgram scheme) [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer d hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLAStructuredSchurUpdateProducts
