module

public import SpectralRegularisation.Implementation.StructuredInverseSchurRootWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurCaller
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurTrace
  NLAStructuredInverseSchurRoot

theorem schurProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (d : Data) (s : MachineState)
    (hp : s.pc = before.length) (h : Inputs d s) (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect s.memory d.k d.n d.n*M = 1) (hMK : M*readRect s.memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d s.memory M)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (rightValues d s.memory)) :
    ∃ ticks final, execute (embedProgram before (schurProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (schurProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (sources scheme) ∧ ticks ≤ schurClock q R d ∧
      readRect final.memory (schurBase d) d.n d.n = S d s.memory ∧
      readRect final.memory (upperSolve d) d.n d.n = P d s.memory ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d s.memory ∧
      readRect final.memory (correction d) d.n d.n = Q d s.memory*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧ LiveValues d s.memory final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : Inputs d sourceState := Inputs.transfer d h (by intro i hlo hhi;rfl)
  obtain ⟨t,result,he,hh,hpc,ht,hS,hP,hQ,hC,hCache,hLive,hm,hi,hr⟩ :=
    schurProgram_correct scheme hq d sourceState rfl hSource hLayout M hKM hMK hDisp hApart hInjective
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (schurProgram scheme) after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before (schurProgram scheme) after stop result hh,
    congrArg (before.length+·) hpc,ht,hS,hP,hQ,hC,Caches.transfer d hCache (by intro i hlo hhi;rfl),
    ⟨hLive.left_eq,hLive.right_eq,hLive.u_eq,hLive.v_eq,hLive.source_memory⟩,hm,hi,hr⟩

end NLAStructuredInverseSchurCaller
