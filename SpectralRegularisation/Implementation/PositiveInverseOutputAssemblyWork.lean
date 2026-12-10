module

public import SpectralRegularisation.Implementation.PositiveInverseControlFlowWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseOutputAssembly
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseOutputFold NLAPositiveInverseUpperPhase NLAMatrixMemoryRefinement
open NLAPositiveGramSchur NLAFastGramInverseAlgebra

theorem output_assembly_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (d stage base stack depth : ℕ) (hd : 1 ≤ d) (s : MachineState)
    (h : Controls (d+d) d stage base stack depth s) :
    ∃ ticks final, ChainExecution (sources scheme 13) s ticks final ∧ ticks ≤ 320*((d+d)*(d+d)+1) ∧
      Controls (d+d) d stage base stack depth final ∧
      splitMatrix d d (readMatrix final.memory (output base (d+d)) (d+d)) = Matrix.fromBlocks
        (readMatrix s.memory (slot base (d+d) 12) d+readMatrix s.memory (slot base (d+d) 26) d)
        (-readMatrix s.memory (slot base (d+d) 22) d) (-readMatrix s.memory (slot base (d+d) 24) d)
        (readMatrix s.memory (slot base (d+d) 20) d) ∧
      (∀ a, a < output base (d+d) ∨ output base (d+d)+2*(d+d)*(d+d) ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,he,ht,hFinal,hBlocks,hm,hi,hr⟩ := output_phase_trace scheme (d+d) d stage base stack depth
    hd (by omega) s h
  have h00 := hBlocks 0 0
  have h01 := hBlocks 0 1
  have h10 := hBlocks 1 0
  have h11 := hBlocks 1 1
  simp [contribution,inverseTerms] at h00 h01 h10 h11
  refine ⟨ticks,final,he,ht,hFinal,?_,hm,hi,hr⟩
  rw [NLAPositiveInverseBlockAlgebra.split_readMatrix,h00,h01,h10,h11]

/-- The full post-second-return arithmetic tail executes the last three fast
products and every output store. Supplied K,T are mathematical readings of
already computed ordinary arrays; recursive correctness supplies their laws. -/
theorem upper_output_execution {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d stage base stack depth : ℕ) (hd : 1 ≤ d) (s : MachineState)
    (hpc : s.pc = address scheme 12) (h : Controls (d+d) d stage base stack depth s)
    (K B C T : CMatrix d)
    (hK : readMatrix s.memory (slot base (d+d) 12) d = K)
    (hP : readMatrix s.memory (slot base (d+d) 14) d = K*B)
    (hQ : readMatrix s.memory (slot base (d+d) 16) d = C*K)
    (hT : readMatrix s.memory (slot base (d+d) 20) d = T) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = address scheme 5 ∧
      ticks ≤ 3*NLAUniformMatrixRoot.rootClock q R d+520*((d+d)*(d+d)+1) ∧
      Controls (d+d) d stage base stack depth final ∧
      splitMatrix d d (readMatrix final.memory (output base (d+d)) (d+d)) = assembleInverse K B C T ∧
      (∀ a, a < output base (d+d) ∨ childBase q R base (d+d) ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t1,upper,hUpper,ht1,hUpperControls,hU,hV,hW,hm1,hi1,hr1⟩ := upper_phase_trace scheme hq
    (d+d) d stage base stack depth (by omega) hd (by omega) s h
  have heUpper := execute_sources scheme 12 t1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources,productAndStoreSources,productSources,copySlotsSources]) s upper hpc hUpper
  let upperPC : MachineState := {upper with pc := address scheme 13}
  obtain ⟨t2,result,hOutput,ht2,hFinal,hValue,hm2,hi2,hr2⟩ := output_assembly_trace scheme d stage base stack depth
    hd upperPC (hUpperControls.with_pc _)
  have heOutput := execute_sources scheme 13 t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources,zeroOutputSources]) upperPC result rfl hOutput
  have low (offset : ℕ) (hOffset : offset+2 ≤ 22) :
      readMatrix upper.memory (slot base (d+d) offset) d = readMatrix s.memory (slot base (d+d) offset) d := by
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s.memory upper.memory (slot base (d+d) offset) d
      (slot base (d+d) 22) (slot_gap base (d+d) d offset 22 (by omega) hOffset)
      (by intro a ha;exact hm1 a (Or.inl ha))
  change splitMatrix d d (readMatrix result.memory (output base (d+d)) (d+d)) = _ at hValue
  rw [low 12 (by decide),low 20 (by decide),hU,hV,hW,hK,hP,hQ,hT] at hValue
  let final : MachineState := {result with pc := address scheme 5}
  have he : execute (inverseProgram scheme) (t1+t2) s = some final := by
    rw [execute_add,heUpper,Option.bind_some]
    exact heOutput
  refine ⟨t1+t2,final,he,rfl,by omega,hFinal.with_pc _,?_,?_,?_,?_⟩
  · simpa only [assembleInverse] using hValue
  · intro a ha
    have hOutEnd := output_before_child q R base (d+d)
    have hOutputApart : a < output base (d+d) ∨ output base (d+d)+2*(d+d)*(d+d) ≤ a := by omega
    have hUpperApart : a < slot base (d+d) 22 ∨ childBase q R base (d+d) ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base (d+d) 2 22 (by decide)))
      · exact Or.inr ha
    exact (hm2 a hOutputApart).trans (hm1 a hUpperApart)
  · intro i hi hs
    exact (hi2 i hi hs).trans (hi1 i hi hs)
  · intro i hi
    exact (hr2 i hi).trans (hr1 i hi)

end NLAPositiveInverseOutputAssembly
