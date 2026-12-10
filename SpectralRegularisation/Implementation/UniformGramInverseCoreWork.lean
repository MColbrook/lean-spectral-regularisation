module

public import SpectralRegularisation.Implementation.UniformGramInversePreparationWork
public import SpectralRegularisation.Implementation.UniformGramInverseCropAlgebraWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseCore
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAPositiveInverseLayout
open NLAMatrixMemoryRefinement NLAFastGramInverseRuntime
open scoped ComplexOrder

def coreSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program inverseArguments,NLAUniformPositiveInverseProgram.inverseProgram scheme]

theorem core_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n N level a out : ℕ) (hOrder : N = 2^level) (s : MachineState)
    (h : Caches q R n N level a out s) (hz : s.indices 1110 = 0)
    (hPositive : (readMatrix s.memory (gramBase n N a out) N).PosDef) :
    ∃ ticks final, ChainExecution (coreSources scheme) s ticks final ∧ ticks ≤ inverseClock q R 2000 level+7 ∧
      Caches q R n N level a out final ∧
      readMatrix final.memory (output (gramBase n N a out) N) N*readMatrix s.memory (gramBase n N a out) N = 1 ∧
      readMatrix final.memory (transposeBase n N a out) N = readMatrix s.memory (transposeBase n N a out) N ∧
      (∀ x, x < freshBase n a out ∨ recoveryBase q R n N level a out ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := run inverseArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct inverseArguments {s with pc := 0} rfl
  have hValues : arguments.indices 1100 = N ∧ arguments.indices 1200 = gramBase n N a out ∧
      arguments.indices 1201 = rootStack q R n N a out ∧ arguments.indices 1202 = 0 := by
    simp [arguments,inverseArguments,run,applyAssignment,value,destination,h.capacity,h.gram,h.stack,hz]
  have argumentIndex (i : ℕ) (hi : 1250 ≤ i) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [inverseArguments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  obtain ⟨t,final,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ := NLAPositiveInverseBackend.positiveProgram_correct scheme hq
    level N (gramBase n N a out) (rootStack q R n N a out) hOrder {arguments with pc := 0}
      rfl hValues.1 hValues.2.1 hValues.2.2.1 hValues.2.2.2 (by simpa only [hMemory] using hPositive) le_rfl
  have hFinal : Caches q R n N level a out final := h.transfer
    (by intro i hi' hHigh;exact (hi i hi').trans (argumentIndex i hi'))
  have hOutputStack : output (gramBase n N a out) N ≤ rootStack q R n N a out := by
    exact (Nat.le_add_right _ _).trans ((output_before_child q R (gramBase n N a out) N).trans
      (NLAPositiveInverseSubtreeFrames.child_base_le_arena_end q R (gramBase n N a out) N))
  have hTransposeEnd : transposeBase n N a out+2*N*N ≤ output (gramBase n N a out) N := by
    unfold transposeBase gramBase output slot
    nlinarith only []
  have hAH := NLAMatrixPaddingMemory.readMatrix_low_frame arguments.memory final.memory (transposeBase n N a out) N
    (output (gramBase n N a out) N) hTransposeEnd
      (by intro x hx;exact hm x (Or.inl hx) (Or.inl (hx.trans_le hOutputStack)))
  rw [hMemory] at hLeft hAH
  have hTail := ChainExecution.cons (NLAUniformPositiveInverseProgram.inverseProgram scheme) [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program inverseArguments) _ s arguments final 4 _ heArgs hhArgs hTail
  refine ⟨t+6,final,?_,by omega,hFinal,hLeft,hAH,?_,?_,?_⟩
  · simpa only [coreSources,show 4+1+(t+1+0) = t+6 by omega] using hTrace
  · intro x hx
    have hLow : freshBase n a out ≤ output (gramBase n N a out) N := by unfold gramBase output slot;omega
    have hFirst : x < output (gramBase n N a out) N ∨ arenaEnd q R (gramBase n N a out) N ≤ x := by
      change x < _ ∨ rootStack q R n N a out ≤ x
      unfold recoveryBase at hx
      omega
    have hSecond : x < rootStack q R n N a out ∨ rootStack q R n N a out+3*level ≤ x := by
      unfold recoveryBase at hx
      omega
    exact (hm x hFirst hSecond).trans (congrFun hMemory x)
  · intro i hi'
    exact (hi i (by omega)).trans (argumentIndex i (by omega))
  · intro i hi'
    exact (hr i hi').trans (congrFun hRegisters i)

end NLAUniformGramInverseCore
