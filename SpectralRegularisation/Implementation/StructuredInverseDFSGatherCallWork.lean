module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLayoutWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSGatherCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot

def stridedRect (memory : ℕ → ℝ) (source rows stride cols : ℕ) : Matrix (Fin rows) (Fin cols) ℂ :=
  fun i j => Complex.mk (memory (source+2*(stride*i.val+j.val)))
    (memory (source+2*(stride*i.val+j.val)+1))

/-- Charged setup followed by an actual ordinary strided rectangular read.
The six forthcoming fixed calls discharge the setup equalities by computation. -/
theorem gather_call (args : List Assignment) (rows stride cols source output : ℕ) (s : MachineState)
    (hArgs : (run args {s with pc := 0}).indices 1400 = rows ∧
      (run args {s with pc := 0}).indices 1401 = cols ∧
      (run args {s with pc := 0}).indices 1402 = stride ∧
      (run args {s with pc := 0}).indices 1403 = source ∧
      (run args {s with pc := 0}).indices 1404 = output)
    (hDest : ∀ a ∈ args, destination a < 6100)
    (hProtected : ∀ a ∈ args, destination a < 6000 ∨ 6053 ≤ destination a) (hCols : cols ≤ stride)
    (hSeparate : source+2*rows*stride ≤ output ∨ output+2*rows*cols ≤ source) :
    ∃ ticks final, ChainExecution [program args,NLARectangularCropRows.cropProgram] s ticks final ∧
      ticks ≤ rows*(12*cols+13)+args.length+11 ∧
      readRect final.memory output rows cols = stridedRect s.memory source rows stride cols ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  obtain ⟨t,final,he,hh,hpc,ht,hWords,hm,hInputs,hi,hr⟩ :=
    cropProgram_correct rows stride cols source output {arguments with pc := 0} rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 hArgs.2.2.2.2 hCols hSeparate
  have hmArgs : arguments.memory = s.memory := run_memory _ _
  have hrArgs : arguments.registers = s.registers := run_reals _ _
  have hValue := cropProgram_rectangular_values rows stride cols source output arguments.memory final.memory hWords
  rw [hmArgs] at hValue
  have hTail := ChainExecution.cons NLARectangularCropRows.cropProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s arguments final args.length _ heArgs hhArgs hTail,
    by omega,hValue,?_,?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hlo hhi
    apply (hi i (by omega)).trans
    change (run args {s with pc := 0}).indices i = s.indices i
    apply run_index_outside
    intro a ha
    have hBound := hProtected a ha
    omega
  · intro i hi'
    apply (hi i (by omega)).trans
    change (run args {s with pc := 0}).indices i = s.indices i
    apply run_index_outside
    intro a ha
    have hBound := hDest a ha
    omega
  · intro i hi'
    exact (hr i hi').trans (congrFun hrArgs i)

theorem stridedRect_square_block (N n base row column : ℕ) (memory : ℕ → ℝ) :
    stridedRect memory (base+2*(row*n*N+column*n)) n N n =
      NLAMatrixMemoryRefinement.readBlock memory base N n row column := by
  rfl

end NLAStructuredInverseDFSGatherCall
