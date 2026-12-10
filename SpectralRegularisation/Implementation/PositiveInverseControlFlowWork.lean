module

public import SpectralRegularisation.Implementation.PositiveInverseOutputFoldWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseControlFlow
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations

theorem return_to_pop {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (depth : ℕ)
    (s : MachineState) (hpc : s.pc = address scheme 5)
    (hDepth : s.indices 1202 = depth+1) (hOne : s.indices 1111 = 1) :
    execute (inverseProgram scheme) 1 s = some {s with pc := address scheme 6} := by
  have hf := return_fetch scheme s hpc
  simp [execute,step,hf,hDepth,hOne]

theorem choose_first_child {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc = address scheme 7)
    (hStage : s.indices 1101 = 0) (hOne : s.indices 1111 = 1) :
    execute (inverseProgram scheme) 1 s = some {s with pc := address scheme 8} := by
  have hf := stage_fetch scheme s hpc
  simp [execute,step,hf,hStage,hOne]

theorem choose_second_child {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc = address scheme 7)
    (hStage : s.indices 1101 = 1) (hOne : s.indices 1111 = 1) :
    execute (inverseProgram scheme) 1 s = some {s with pc := address scheme 11} := by
  have hf := stage_fetch scheme s hpc
  simp [execute,step,hf,hStage,hOne]

theorem halt_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 15) : (inverseProgram scheme)[s.pc]? = some .halt := by
  rw [hpc,program_split scheme 15 (by decide),←beforeBlocks_length scheme 15 (by decide)]
  simpa only [block,show (15:ℕ) ≠ 0 by decide,show (15:ℕ) ≠ 5 by decide,
    show (15:ℕ) ≠ 7 by decide,ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 15) (afterBlocks scheme 15) .halt

theorem return_to_halt {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc = address scheme 5)
    (hDepth : s.indices 1202 = 0) (hOne : s.indices 1111 = 1) :
    execute (inverseProgram scheme) 1 s = some {s with pc := address scheme 15} ∧
      Halted (inverseProgram scheme) {s with pc := address scheme 15} := by
  have hf := return_fetch scheme s hpc
  refine ⟨by simp [execute,step,hf,hDepth,hOne],halt_fetch scheme _ rfl⟩

end NLAPositiveInverseControlFlow
