module

public import SpectralRegularisation.Implementation.SourceGramInverseRootWork
public import SpectralRegularisation.Implementation.DenseSkinnyRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseRootWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryProductCalls
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramCallTools NLARectangularCropRoot

def LowArguments (cutoff : ℕ) (args : List Assignment) : Prop :=
  ∀ a∈args, destination a<cutoff

theorem arguments_frame (cutoff : ℕ) (args : List Assignment) (hLow : LowArguments cutoff args)
    (s : MachineState) (i : ℕ) (hi : cutoff ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h := hLow a ha
  omega

theorem pair_frame (cutoff : ℕ) (args : List Assignment) (hLow : LowArguments cutoff args)
    (s result : MachineState)
    (hi : ∀ i, cutoff ≤ i → result.indices i=(run args {s with pc:=0}).indices i) :
    ∀ i, cutoff ≤ i → result.indices i=s.indices i := by
  intro i hBound
  exact (hi i hBound).trans (arguments_frame cutoff args hLow {s with pc:=0} i hBound)

theorem readDense_rect (memory : ℕ → ℝ) (a n : ℕ) :
    NLADenseSkinnyTileInputs.readDense memory a n=readRect memory a n n := rfl

theorem readSkinny_rect (memory : ℕ → ℝ) (a n w : ℕ) :
    NLADenseSkinnyTileInputs.readSkinny memory a n w=readRect memory a n w := by
  funext i j
  apply Complex.ext <;> dsimp [NLADenseSkinnyTileInputs.readSkinny,NLAThinTileInputs.readLeft,
    NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,readRect]
  all_goals congr 1 <;> ring

/-- Actual dense-times-skinny execution plus its ordinary argument program.
No product or execution witness is an input. The value contract uses the
same ordinary row-major readRect interface as the source Gram certificate. -/
theorem dense_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (cutoff : ℕ) (hCutoff : 1630 ≤ cutoff) (args : List Assignment) (hLow : LowArguments cutoff args)
    (n w a b output : ℕ) (s : MachineState)
    (hInput : NLADenseSkinnySetup.RawInputs n w a b output (run args {s with pc:=0})) :
    ∃ ticks final, ChainExecution [program args,NLADenseSkinnyProgram.denseSkinnyProgram scheme] s ticks final ∧
      ticks ≤ NLADenseSkinnyRoot.rootClock q R n w+args.length+2 ∧
      readRect final.memory output n w=readRect s.memory a n n*readRect s.memory b n w ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLADenseSkinnyRoot.denseSkinnyProgram_correct scheme hq n w a b output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.n_eq,hInput.w_eq,hInput.left_eq,hInput.right_eq,hInput.output_eq⟩
  have hFresh : output ≤ NLADenseSkinnySetup.freshBase n w a b output := by
    dsimp [NLADenseSkinnySetup.freshBase]
    omega
  rw [readSkinny_rect,readDense_rect,readSkinny_rect] at hValue
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx) (Or.inl (by omega))),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

/-- Actual skinny-times-dense execution. This is the second inverse
displacement factor, with its own full loop and allocation charge. -/
theorem skinny_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (cutoff : ℕ) (hCutoff : 1730 ≤ cutoff) (args : List Assignment) (hLow : LowArguments cutoff args)
    (n w a b output : ℕ) (s : MachineState)
    (hInput : NLASkinnyDenseProgram.Inputs n w a b output (run args {s with pc:=0})) :
    ∃ ticks final, ChainExecution [program args,NLASkinnyDenseProgram.skinnyDenseProgram scheme] s ticks final ∧
      ticks ≤ NLASkinnyDenseProgram.rootClock q R n w+args.length+2 ∧
      readRect final.memory output w n=readRect s.memory b w n*readRect s.memory a n n ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLASkinnyDenseRoot.skinnyDenseProgram_correct scheme hq n w a b output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.n_eq,hInput.w_eq,hInput.left_eq,hInput.right_eq,hInput.output_eq⟩
  have hFresh : output ≤ NLASkinnyDenseProgram.freshBase n w a b output := by
    dsimp [NLASkinnyDenseProgram.freshBase]
    omega
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx) (Or.inl (by omega))),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

end NLASourceRecoveryProductCalls
