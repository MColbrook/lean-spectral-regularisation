module

public import SpectralRegularisation.Implementation.RectangularCropLoopWork

@[expose] public section

noncomputable section
namespace NLARectangularCropRoot
open DeterministicSpectralRegularisation NLARectangularCropRows NLARectangularCropLoop

def setup (s : MachineState) : MachineState := {s with
  pc := 8
  indices := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update s.indices
      1410 0) 1411 0) 1412 1) 1413 2)
      1414 (s.indices 1403)) 1415 (s.indices 1404))
      1416 (2*s.indices 1402)) 1417 (2*s.indices 1401)}

def readRect (memory : ℕ → ℝ) (base rows cols : ℕ) : Matrix (Fin rows) (Fin cols) ℂ :=
  fun i j => Complex.mk (memory (base+2*(cols*i.val+j.val)))
    (memory (base+2*(cols*i.val+j.val)+1))

theorem setup_execute (s : MachineState) (hp : s.pc = 0) :
    execute cropProgram 8 s = some (setup s) := by
  simp [execute,step,cropProgram,embedProgram,entryCode,copyWordsProgram,
    relocateInstruction,hp,setup,Nat.mul_comm]

theorem cropProgram_index_writes : programIndexWritesBelow cropProgram 1420 := by rfl

theorem cropProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow cropProgram 9 := by rfl

theorem cropProgram_keeps_input (i : ℕ) (hlo : 1400 ≤ i) (hhi : i < 1405) :
    programKeepsIndex cropProgram i := by
  simp [programKeepsIndex,cropProgram,embedProgram,entryCode,copyWordsProgram,suffix,
    relocateInstruction,Instruction.indexDestination]
  omega

/-- Actual uniform rectangular row crop, including all setup and loop control.
Only ordinary real-word reads/writes and Nat address operations are executed.
The input is a stored strided array, rather than a matrix-evaluation oracle. -/
theorem cropProgram_correct (rows stride cols source destination : ℕ) (s : MachineState)
    (hp : s.pc = 0) (hRows : s.indices 1400 = rows) (hCols : s.indices 1401 = cols)
    (hStride : s.indices 1402 = stride) (hSource : s.indices 1403 = source)
    (hDestination : s.indices 1404 = destination) (hc : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ destination ∨ destination+2*rows*cols ≤ source) :
    ∃ ticks final, execute cropProgram ticks s = some final ∧ Halted cropProgram final ∧
      final.pc = 26 ∧ ticks ≤ rows*(12*cols+13)+9 ∧
      (∀ i < rows, ∀ j < 2*cols,
        final.memory (destination+2*i*cols+j) = s.memory (source+2*i*stride+j)) ∧
      (∀ x, x < destination ∨ destination+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1400 ≤ i → i < 1405 → final.indices i = s.indices i) ∧
      (∀ i, 1420 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hInv : Invariant rows stride cols source destination s.memory 0 (setup s) := by
    constructor <;> simp [setup,hSource,hDestination,hStride,hCols]
  obtain ⟨t,final,he,hpc,hFinal,ht⟩ := loop_execute rows stride cols source destination s.memory
    hc hSeparate (setup s) rfl (by simp [setup]) (by simp [setup,hRows]) (by simp [setup]) hInv
  have heAll : execute cropProgram (8+t) s = some final := by
    rw [execute_add,setup_execute s hp,Option.bind_some,he]
  refine ⟨8+t,final,heAll,?_,hpc,by omega,hFinal.copied,hFinal.frame,?_,?_,?_⟩
  · change cropProgram[final.pc]? = some .halt
    rw [hpc];rfl
  · intro i hlo hhi
    exact execute_keeps_index cropProgram i (8+t) s final (cropProgram_keeps_input i hlo hhi) heAll
  · exact execute_keeps_large_indices cropProgram 1420 (8+t) s final cropProgram_index_writes heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals cropProgram 9 (8+t) s final cropProgram_real_writes heAll

theorem cropProgram_rectangular_values (rows stride cols source destination : ℕ)
    (initial final : ℕ → ℝ)
    (hWords : ∀ i < rows, ∀ j < 2*cols,
      final (destination+2*i*cols+j) = initial (source+2*i*stride+j)) :
    readRect final destination rows cols = fun i j =>
      Complex.mk (initial (source+2*(stride*i.val+j.val)))
        (initial (source+2*(stride*i.val+j.val)+1)) := by
  funext i j
  unfold readRect
  have hEven := hWords i.val i.isLt (2*j.val) (by omega)
  have hOdd := hWords i.val i.isLt (2*j.val+1) (by omega)
  have hEven' : final (destination+2*(cols*i.val+j.val)) =
      initial (source+2*(stride*i.val+j.val)) := by convert hEven using 1 <;> congr 1 <;> ring
  have hOdd' : final (destination+2*(cols*i.val+j.val)+1) =
      initial (source+2*(stride*i.val+j.val)+1) := by convert hOdd using 1 <;> congr 1 <;> ring
  rw [hEven',hOdd']

end NLARectangularCropRoot



