module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinTraceWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement NLAPositiveGramSchur
  NLAStructuredInverseBlockJoinProgram NLAStructuredInverseBlockJoinTrace

theorem joinProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (joinProgram scheme).length = programSize (sources scheme)+1 := by
  simp [joinProgram,chainCode_length,programSize]

/-- Charged ordinary block assembly; the preceding algorithm must actually
compute the five input matrices. There is no matrix-product or inverse oracle. -/
theorem joinProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (d : Data) (hn : 1 ≤ d.n) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hLayout : Layout d) :
    ∃ ticks final, execute (joinProgram scheme) ticks s = some final ∧ Halted (joinProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ joinClock d.n ∧
      splitMatrix d.n d.n (readMatrix final.memory d.output (d.n+d.n)) = Matrix.fromBlocks
        (readMatrix s.memory d.k d.n+readMatrix s.memory d.correction d.n)
        (-readMatrix s.memory d.upper d.n) (-readMatrix s.memory d.lower d.n)
        (readMatrix s.memory d.childInverse d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < d.scratch ∨ workspaceEnd d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hBlocks,hm,hi,hr⟩ := join_trace scheme d hn s h hLayout
  have hNonempty : sources scheme ≠ [] := by simp [sources,NLAStructuredInverseBlockJoinProgram.prepareSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hBlocks,hm,hi,hr⟩
  change (joinProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [joinProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStructuredInverseBlockJoinRoot
