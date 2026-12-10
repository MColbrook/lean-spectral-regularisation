module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeTraceWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAThinNodeMaterializeProgram NLAThinNodeMaterializeSetup
  NLAThinNodeMaterializeThinCall NLAThinNodeMaterializeTrace

theorem materializeProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (materializeProgram scheme).length = programSize (sources scheme)+1 := by
  simp [materializeProgram,chainCode_length,programSize]

theorem materializeProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s)
    (hSeparate : OutputSeparated d) (hApart : NodesApart d s.memory) :
    ∃ ticks final, execute (materializeProgram scheme) ticks s = some final ∧
      Halted (materializeProgram scheme) final ∧ final.pc = programSize (sources scheme) ∧
      ticks ≤ materializeClock q R d ∧ readRect final.memory d.output d.n d.n = quotientMatrix d s.memory ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+2*d.n*d.n ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 2150 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValue,hCaches,hm,hi,hr⟩ :=
    materialize_trace scheme hq d s h hSeparate hApart
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hValue,
    Caches.transfer d hCaches (by intro i hlo hhi;rfl),hm,hi,hr⟩
  change (materializeProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [materializeProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAThinNodeMaterializeRoot
