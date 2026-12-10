module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildTraceWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot NLAPositiveGramSchur
  NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildTrace NLAStructuredInverseAfterChildModel

theorem afterChildProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (afterChildProgram scheme).length = programSize (sources scheme)+1 := by
  simp [afterChildProgram,chainCode_length,programSize]

/-- Every zero, negation, second Schur call, block copy, sign and final store
is executed. The full DFS must still supply the actual retained-array laws. -/
theorem afterChildProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (hn : 1 ≤ d.n) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hLayout : Layout d)
    (hAlg : AlgebraInputs d s.memory)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (leftValues d s.memory)) :
    ∃ ticks final, execute (afterChildProgram scheme) ticks s = some final ∧ Halted (afterChildProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ afterChildClock q R d ∧
      splitMatrix d.n d.n (NLAMatrixMemoryRefinement.readMatrix final.memory d.output (d.n+d.n)) = fromBlocks
        (readRect s.memory d.k d.n d.n+(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n)*readRect s.memory d.q d.n d.n)
        (-(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n))
        (-(readRect s.memory d.t d.n d.n*readRect s.memory d.q d.n d.n))
        (readRect s.memory d.t d.n d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < d.base ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hBlocks,hm,hi,hr⟩ := after_child_trace scheme hq d hn s h hLayout hAlg hApart hInjective
  have hNonempty : sources scheme ≠ [] := by simp [sources,prefixSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hBlocks,hm,hi,hr⟩
  change (afterChildProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [afterChildProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStructuredInverseAfterChildRoot
