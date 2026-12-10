module

public import SpectralRegularisation.Implementation.SkinnyDenseSetupWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseCalls
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLASkinnyDenseProgram NLASkinnyDenseSetup
open scoped ComplexConjugate

/-- The hypotheses describe the results of a concrete charged list of Nat
assignments. They contain neither matrix values nor a supplied execution. -/
theorem transpose_call (args : List Assignment) (rows cols source destination : ℕ)
    (n w a b output : ℕ) (s : MachineState) (h : Caches n w a b output s)
    (hArgs : NLARectangularConjugateTranspose.Inputs rows cols source destination (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 1700 ≤ i → (run args {s with pc := 0}).indices i = s.indices i) :
    ∃ ticks final, ChainExecution [program args,NLARectangularConjugateTranspose.transposeProgram] s ticks final ∧
      ticks ≤ 80*(rows+cols+1)^2+args.length+2 ∧
      readRect final.memory destination cols rows = (readRect s.memory source rows cols)ᴴ ∧
      Caches n w a b output final ∧
      (∀ x, (x < destination ∨ destination+2*rows*cols ≤ x) →
        (x < NLARectangularConjugateTranspose.freshBase rows cols source destination ∨
          NLARectangularConjugateTranspose.workspaceEnd rows cols source destination ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hReady : Caches n w a b output ready := Caches.transfer n w a b output h
    (by intro i hlo hhi;exact hArgsFrame i hlo)
  have hRect : NLARectangularConjugateTranspose.Inputs rows cols source destination {ready with pc := 0} :=
    ⟨hArgs.rows_eq,hArgs.cols_eq,hArgs.source_eq,hArgs.output_eq⟩
  obtain ⟨t,final,he,hh,hp,ht,hValue,hInputs,hm,hi,hr⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct rows cols source destination {ready with pc := 0} rfl hRect
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  have tailTrace := ChainExecution.cons NLARectangularConjugateTranspose.transposeProgram [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer n w a b output hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i (by omega))
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem product_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b output : ℕ) (s : MachineState) (h : Caches n w a b output s) :
    ∃ ticks final, ChainExecution [program productArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme] s ticks final ∧
      ticks ≤ NLADenseSkinnyRoot.rootClock q R n w+7 ∧
      readRect final.memory (productBase n w a b output) n w =
        readRect s.memory (freshBase n w a b output) n n*readRect s.memory (rightBase n w a b output) n w ∧
      Caches n w a b output final ∧
      (∀ x, (x < productBase n w a b output ∨ productBase n w a b output+2*n*w ≤ x) →
        (x < NLADenseSkinnySetup.freshBase n w (freshBase n w a b output) (rightBase n w a b output) (productBase n w a b output) ∨
          NLADenseSkinnyGridInvariant.workspaceEnd q R n w (freshBase n w a b output) (rightBase n w a b output) (productBase n w a b output) ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run productArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct productArguments {s with pc := 0} rfl
  have hArgsFrame (i : ℕ) (hi : 1700 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [productArguments,destination]
    omega
  have hReady : Caches n w a b output ready := Caches.transfer n w a b output h (by intro i hlo hhi;exact hArgsFrame i hlo)
  have hArgs : NLADenseSkinnySetup.RawInputs n w (freshBase n w a b output)
      (rightBase n w a b output) (productBase n w a b output) {ready with pc := 0} := by
    constructor <;> simp [ready,productArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.fresh_eq,h.right_base,h.product_base,h.zero]
  obtain ⟨t,final,he,hh,hp,ht,hValue,hInputs,hm,hi,hr⟩ :=
    NLADenseSkinnyRoot.denseSkinnyProgram_correct scheme hq n w (freshBase n w a b output)
      (rightBase n w a b output) (productBase n w a b output) {ready with pc := 0} rfl hArgs
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs,readDense_eq_readRect,readSkinny_eq_readRect,readSkinny_eq_readRect] at hValue
  have tailTrace := ChainExecution.cons (NLADenseSkinnyProgram.denseSkinnyProgram scheme) [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨5+1+(t+1+0),final,
    ChainExecution.cons (program productArguments) _ s ready final 5 _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer n w a b output hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i (by omega))
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLASkinnyDenseCalls
