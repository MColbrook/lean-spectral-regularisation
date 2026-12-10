module

public import SpectralRegularisation.Implementation.LiveSchurUpdateTraceWork

@[expose] public section

noncomputable section
namespace NLALiveSchurUpdateRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
  NLALiveSchurUpdateProgram NLALiveSchurUpdateTrace

theorem liveProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (liveProgram scheme).length = programSize (NLALiveSchurUpdateProgram.sources scheme)+1 := by
  simp [liveProgram,chainCode_length,programSize]

/-- Actual Schur update followed by charged downward copies of the two factors
needed after recursion. The supplied stored K is still a client premise. -/
theorem liveProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (left right : ℕ) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s)
    (hLeft : s.indices 2400 = left) (hRight : s.indices 2401 = right)
    (hSeparate : d.outU+words d ≤ d.outV ∨ d.outV+words d ≤ d.outU)
    (hOrder : left+words d ≤ right) (hBefore : right+words d ≤ min d.outU d.outV) :
    ∃ ticks final, execute (liveProgram scheme) ticks s = some final ∧ Halted (liveProgram scheme) final ∧
      final.pc = programSize (NLALiveSchurUpdateProgram.sources scheme) ∧ ticks ≤ liveClock q R d ∧
      readRect final.memory d.outU d.n d.w = readRect s.memory d.u2 d.n d.w-
        readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory d.outV d.w d.n = readRect s.memory d.v2 d.w d.n-
        readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory left d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory right d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      Caches d final ∧
      (∀ x, x < left → final.memory x = s.memory x) ∧
      (∀ x, (x < left ∨ left+words d ≤ x) → (x < right ∨ right+words d ≤ x) →
        (x < d.outU ∨ d.outU+words d ≤ x) → (x < d.outV ∨ d.outV+words d ≤ x) →
        (x < freshBase d ∨ NLAStructuredSchurUpdateGeometry.workspaceEnd q R d ≤ x) →
          final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hU,hV,hL,hR,hCache,hLow,hm,hi,hr⟩ :=
    live_trace scheme hq d left right s h hLeft hRight hSeparate hOrder hBefore
  have hNonempty : NLALiveSchurUpdateProgram.sources scheme ≠ [] := by
    simp [NLALiveSchurUpdateProgram.sources,NLAStructuredSchurUpdateProgram.sources]
  have he := chainExecution_compile hTrace [] [.halt]
    (programSize (NLALiveSchurUpdateProgram.sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (NLALiveSchurUpdateProgram.sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hU,hV,hL,hR,
    Caches.transfer d hCache (by intro i hlo hhi;rfl),hLow,hm,hi,hr⟩
  change (liveProgram scheme)[programSize (NLALiveSchurUpdateProgram.sources scheme)]? = some .halt
  rw [liveProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLALiveSchurUpdateRoot
