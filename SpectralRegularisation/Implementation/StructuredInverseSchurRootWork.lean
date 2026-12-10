module

public import SpectralRegularisation.Implementation.StructuredInverseSchurTraceWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurTrace

theorem schurProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (schurProgram scheme).length = programSize (sources scheme)+1 := by
  simp [schurProgram,chainCode_length,programSize]

/-- The complete actual stage between the two recursive children. It takes
the stored first-child inverse, computes the two solves and Schur generators,
materializes the full Schur complement (including its diagonal), and retains
all parent factors below the next child's canonical prefix. -/
theorem schurProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect s.memory d.k d.n d.n*M = 1) (hMK : M*readRect s.memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d s.memory M)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (rightValues d s.memory)) :
    ∃ ticks final, execute (schurProgram scheme) ticks s = some final ∧ Halted (schurProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ schurClock q R d ∧
      readRect final.memory (schurBase d) d.n d.n = S d s.memory ∧
      readRect final.memory (upperSolve d) d.n d.n = P d s.memory ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d s.memory ∧
      readRect final.memory (correction d) d.n d.n = Q d s.memory*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧ LiveValues d s.memory final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hS,hP,hQ,hC,hCache,hLive,hm,hi,hr⟩ :=
    schur_trace scheme hq d s h hLayout M hKM hMK hDisp hApart hInjective
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hS,hP,hQ,hC,Caches.transfer d hCache (by intro i hlo hhi;rfl),
    ⟨hLive.left_eq,hLive.right_eq,hLive.u_eq,hLive.v_eq,hLive.source_memory⟩,hm,hi,hr⟩
  change (schurProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [schurProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStructuredInverseSchurRoot
