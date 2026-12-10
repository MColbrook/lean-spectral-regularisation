module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateWords
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup

theorem subtract_call (args : List Assignment) (rows cols a b output : ℕ)
    (d : Data) (s : MachineState) (h : Caches d s)
    (hArgs : (run args {s with pc := 0}).indices 0 = 2*rows*cols ∧
      (run args {s with pc := 0}).indices 15 = a ∧
      (run args {s with pc := 0}).indices 16 = b ∧
      (run args {s with pc := 0}).indices 17 = output)
    (hArgsFrame : ∀ i, 1850 ≤ i → (run args {s with pc := 0}).indices i = s.indices i)
    (hLeft : output+2*rows*cols ≤ a ∨ a+2*rows*cols ≤ output)
    (hRight : output+2*rows*cols ≤ b ∨ b+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,NLARealWordSubtract.subtractProgram] s ticks final ∧
      ticks ≤ 18*rows*cols+args.length+9 ∧
      readRect final.memory output rows cols = readRect s.memory a rows cols-readRect s.memory b rows cols ∧
      Caches d final ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1850 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hReady : Caches d ready := Caches.transfer d h (by intro i hlo hhi;exact hArgsFrame i hlo)
  obtain ⟨t,final,he,hh,hp,ht,hValue,hm,hCount,hi,hr⟩ :=
    NLARealWordSubtractRect.subtractProgram_rectangular_correct rows cols a b output
      {ready with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2 hLeft hRight
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  have tailTrace := ChainExecution.cons NLARealWordSubtract.subtractProgram [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer d hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

theorem rectangular_copy_values (rows cols source output : ℕ) (original final : ℕ → ℝ)
    (hWords : ∀ i < 2*rows*cols, final (output+i) = original (source+i)) :
    readRect final output rows cols = readRect original source rows cols := by
  funext i j
  have hIndex : cols*i.val+j.val < rows*cols := by
    simpa only [Nat.mul_comm] using NLARectangularTileGeometry.rectangular_index_lt rows cols i.val j.val i.isLt j.isLt
  have hEven := hWords (2*(cols*i.val+j.val)) (by nlinarith only [hIndex])
  have hOdd := hWords (2*(cols*i.val+j.val)+1) (by nlinarith only [hIndex])
  apply Complex.ext
  · exact hEven
  · simpa only [readRect,Nat.add_assoc] using hOdd

theorem copy_call (args : List Assignment) (rows cols source output : ℕ)
    (d : Data) (s : MachineState) (h : Caches d s)
    (hArgs : (run args {s with pc := 0}).indices 0 = 2*rows*cols ∧
      (run args {s with pc := 0}).indices 15 = source ∧
      (run args {s with pc := 0}).indices 16 = output)
    (hArgsFrame : ∀ i, 1850 ≤ i → (run args {s with pc := 0}).indices i = s.indices i)
    (hSeparate : output+2*rows*cols ≤ source ∨ source+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,copyWordsProgram] s ticks final ∧
      ticks ≤ 12*rows*cols+args.length+8 ∧
      readRect final.memory output rows cols = readRect s.memory source rows cols ∧
      Caches d final ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1850 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hReady : Caches d ready := Caches.transfer d h (by intro i hlo hhi;exact hArgsFrame i hlo)
  obtain ⟨t,final,he,hh,hWords,hm,hCount,hi,ht⟩ :=
    copyWordsProgram_correct (2*rows*cols) source output {ready with pc := 0}
      rfl hArgs.1 hArgs.2.1 hArgs.2.2 hSeparate
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hValue := rectangular_copy_values rows cols source output ready.memory final.memory hWords
  rw [hmArgs] at hValue
  have hReal := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 t {ready with pc := 0} final (by rfl) he
  have tailTrace := ChainExecution.cons copyWordsProgram [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    by nlinarith,hValue,Caches.transfer d hReady (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hReal i hi').trans (congrFun hrArgs i)

end NLAStructuredSchurUpdateWords
