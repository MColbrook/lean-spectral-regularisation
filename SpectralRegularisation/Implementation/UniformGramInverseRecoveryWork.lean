module

public import SpectralRegularisation.Implementation.UniformGramInverseCoreWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseRecovery
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAPositiveInverseLayout
open NLAMatrixMemoryRefinement NLAUniformGramInverseCropAlgebra

def recoverySources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program recoveryArguments,NLAUniformMatrixRoot.rootProgram scheme]
def cropSources : List Program := [program cropArguments,NLAMatrixBlockGather.blockGatherProgram]
def recoveryEnd (q R n N level a out : ℕ) : ℕ := NLAUniformMatrixRoot.workspaceEnd q R N
  (output (gramBase n N a out) N) (transposeBase n N a out) (recoveryBase q R n N level a out)

theorem recovery_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n N level a out : ℕ) (s : MachineState) (h : Caches q R n N level a out s) :
    ∃ ticks final, ChainExecution (recoverySources scheme) s ticks final ∧ ticks ≤ NLAUniformMatrixRoot.rootClock q R N+7 ∧
      Caches q R n N level a out final ∧ final.indices 1110 = 0 ∧
      readMatrix final.memory (recoveryBase q R n N level a out) N =
        readMatrix s.memory (output (gramBase n N a out) N) N*readMatrix s.memory (transposeBase n N a out) N ∧
      (∀ x, x < freshBase n a out ∨ recoveryEnd q R n N level a out ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := run recoveryArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct recoveryArguments {s with pc := 0} rfl
  have hValues : arguments.indices 1004 = N ∧ arguments.indices 1005 = output (gramBase n N a out) N ∧
      arguments.indices 1006 = transposeBase n N a out ∧ arguments.indices 1007 = recoveryBase q R n N level a out := by
    simp [arguments,recoveryArguments,run,applyAssignment,value,destination,h.capacity,h.inverse,h.transpose,h.recovery]
  have argumentIndex (i : ℕ) (hi : 1250 ≤ i) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [recoveryArguments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  have hZero : arguments.indices 1110 = 0 := by simp [arguments,recoveryArguments,run,applyAssignment,value,destination]
  obtain ⟨t,final,he,hh,hp,ht,hValue,hm,hi,hr⟩ := NLAUniformMatrixRoot.rootProgram_correct scheme hq N
    (output (gramBase n N a out) N) (transposeBase n N a out) (recoveryBase q R n N level a out)
      {arguments with pc := 0} rfl hValues.1 hValues.2.1 hValues.2.2.1 hValues.2.2.2
  rw [hMemory] at hValue
  have hFinal := h.transfer (by intro i hi' hHigh;exact (hi i (by omega)).trans (argumentIndex i hi'))
  have hCover := NLAMatrixRootSetup.rawEnd_covers N (output (gramBase n N a out) N) (transposeBase n N a out)
    (recoveryBase q R n N level a out)
  have hEndCover : recoveryBase q R n N level a out+2*N*N ≤ recoveryEnd q R n N level a out :=
    hCover.2.2.trans (by dsimp only [recoveryEnd,NLAUniformMatrixRoot.workspaceEnd];omega)
  have hLow : freshBase n a out ≤ recoveryBase q R n N level a out := by
    dsimp only [recoveryBase,rootStack,NLAPositiveInverseLayout.arenaEnd,gramBase]
    omega
  have hTail := ChainExecution.cons (NLAUniformMatrixRoot.rootProgram scheme) [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program recoveryArguments) _ s arguments final 5 _ heArgs hhArgs hTail
  refine ⟨t+7,final,?_,by simpa only [NLAUniformMatrixRoot.rootClock] using Nat.add_le_add_right ht 7,
    hFinal,(hi 1110 (by decide)).trans hZero,hValue,?_,?_,?_⟩
  · simpa only [recoverySources,show 5+1+(t+1+0) = t+7 by omega] using hTrace
  · intro x hx
    have hOutApart : x < recoveryBase q R n N level a out ∨ recoveryBase q R n N level a out+2*N*N ≤ x := by omega
    have hWorkApart : x < NLAMatrixRootSetup.rawEnd N (output (gramBase n N a out) N) (transposeBase n N a out)
        (recoveryBase q R n N level a out) ∨ recoveryEnd q R n N level a out ≤ x := by omega
    exact (hm x hOutApart hWorkApart).trans (congrFun hMemory x)
  · intro i hi'
    exact (hi i (by omega)).trans (argumentIndex i (by omega))
  · intro i hi'
    exact (hr i hi').trans (congrFun hRegisters i)

theorem crop_trace (q R n N level a out : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Caches q R n N level a out s) (hz : s.indices 1110 = 0) :
    ∃ ticks final, ChainExecution cropSources s ticks final ∧ ticks ≤ 33*(N*N+1) ∧
      readMatrix final.memory out n = leadingMatrix hN (readMatrix s.memory (recoveryBase q R n N level a out) N) ∧
      (∀ x, x < out ∨ out+2*n*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := run cropArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct cropArguments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = n ∧ arguments.indices 20 = N ∧
      arguments.indices 16 = recoveryBase q R n N level a out ∧ arguments.indices 17 = out := by
    simp [arguments,cropArguments,run,applyAssignment,value,destination,h.rawOrder,h.capacity,h.recovery,h.rawOutput,hz]
  have argumentIndex (i : ℕ) (hi : 1300 ≤ i) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [cropArguments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  have hSeparate : out+2*n*n ≤ recoveryBase q R n N level a out := by
    have hFresh : out+2*n*n ≤ freshBase n a out := le_max_right _ _
    dsimp only [recoveryBase,rootStack,NLAPositiveInverseLayout.arenaEnd,gramBase]
    omega
  obtain ⟨t,final,he,hh,ht,hValue,hm,hi,hr⟩ := gather_block_correct n N (recoveryBase q R n N level a out) 0 0 out
    {arguments with pc := 0} hN (Or.inl (by simpa using hSeparate)) rfl hValues.1 hValues.2.1
      (by simpa using hValues.2.2.1) hValues.2.2.2
  rw [hMemory,leading_readMatrix _ _ _ _ hN] at hValue
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program cropArguments) _ s arguments final 4 _ heArgs hhArgs hTail
  refine ⟨t+6,final,?_,?_,hValue,?_,?_,?_⟩
  · simpa only [cropSources,show 4+1+(t+1+0) = t+6 by omega] using hTrace
  · have hSquare := Nat.mul_self_le_mul_self hN
    nlinarith only [ht,hSquare]
  · intro x hx
    exact (hm x hx).trans (congrFun hMemory x)
  · intro i hi'
    exact (hi i (by omega)).trans (argumentIndex i hi')
  · intro i hi'
    exact (hr i (by omega)).trans (congrFun hRegisters i)

end NLAUniformGramInverseRecovery
