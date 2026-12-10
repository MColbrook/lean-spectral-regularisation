module

public import SpectralRegularisation.Implementation.StoredStructuredProductClientWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductCaller
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductRoot
  NLAStoredStructuredProductSetup NLAStoredStructuredProductNumeratorCall NLAStoredStructuredProductCompletionCall
  NLAStoredStructuredProductClient

theorem structuredProductProgram_mul_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (d : Data) (s : MachineState)
    (hp : s.pc = before.length) (h : Inputs d s) (hSeparated : OutputSeparated d)
    (middle : Matrix (Fin d.n) (Fin d.n) ℂ)
    (hA : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val))*
        readRect s.memory d.a d.n d.n-readRect s.memory d.a d.n d.n*middle =
      readRect s.memory d.ua d.n d.w*readRect s.memory d.va d.w d.n)
    (hB : middle*readRect s.memory d.b d.n d.n-readRect s.memory d.b d.n d.n*
        Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val)) =
      readRect s.memory d.ub d.n d.w*readRect s.memory d.vb d.w d.n)
    (hAligned : ∀ i j : Fin d.n, NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val) =
      NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val) → i=j) :
    ∃ ticks final, execute (embedProgram before (structuredProductProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (structuredProductProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (sources scheme) ∧ ticks ≤ productClock q R d ∧
      readRect final.memory d.output d.n d.n = readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : Inputs d sourceState := Inputs.transfer d h (by intro i hlo hhi;rfl)
  obtain ⟨t,result,he,hh,hpc,ht,hValue,hCache,hm,hi,hr⟩ :=
    structuredProductProgram_mul scheme hq d sourceState rfl hSource hSeparated middle hA hB hAligned
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (structuredProductProgram scheme) after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before (structuredProductProgram scheme) after stop result hh,
    congrArg (before.length+·) hpc,ht,hValue,Caches.transfer d hCache (by intro i hlo hhi;rfl),hm,hi,hr⟩

end NLAStoredStructuredProductCaller
