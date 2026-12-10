module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildRootWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildCaller
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot NLAPositiveGramSchur
  NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildModel NLAStructuredInverseAfterChildTrace

theorem afterChildProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (d : Data) (hn : 1 ≤ d.n) (s : MachineState)
    (hp : s.pc = before.length) (h : Inputs d s) (hLayout : Layout d) (hAlg : AlgebraInputs d s.memory)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (leftValues d s.memory)) :
    ∃ ticks final, execute (embedProgram before (afterChildProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (afterChildProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (sources scheme) ∧ ticks ≤ afterChildClock q R d ∧
      splitMatrix d.n d.n (NLAMatrixMemoryRefinement.readMatrix final.memory d.output (d.n+d.n)) = fromBlocks
        (readRect s.memory d.k d.n d.n+(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n)*readRect s.memory d.q d.n d.n)
        (-(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n))
        (-(readRect s.memory d.t d.n d.n*readRect s.memory d.q d.n d.n))
        (readRect s.memory d.t d.n d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < d.base ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : Inputs d sourceState := NLAStructuredInverseAfterChildSetup.Inputs.transfer d h
    (by intro i hlo hhi;rfl)
  obtain ⟨t,result,he,hh,hpc,ht,hBlocks,hm,hi,hr⟩ :=
    NLAStructuredInverseAfterChildRoot.afterChildProgram_correct scheme hq d hn sourceState rfl hSource hLayout hAlg hApart hInjective
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (afterChildProgram scheme) after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before (afterChildProgram scheme) after stop result hh,
    congrArg (before.length+·) hpc,ht,hBlocks,hm,hi,hr⟩

end NLAStructuredInverseAfterChildCaller
