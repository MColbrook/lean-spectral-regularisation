module

public import SpectralRegularisation.Implementation.StructuredInverseDFSDescentWork
public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSHalf
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSPreparationModel NLAStructuredInverseDFSDescent

structure EntryInputs (N w base cursor depth : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 6000=N
  width : s.indices 6004=w
  base_eq : s.indices 6003=base
  cursor_eq : s.indices 6005=cursor
  depth_eq : s.indices 6006=depth
  stage_eq : s.indices 6001=0
  zero : s.indices 6010=0
  one : s.indices 6011=1
  two : s.indices 6012=2

def halfArguments : List Assignment := [.add 64 6000 6010]
def halfResultArguments : List Assignment := [.add 6002 66 6010]
def halfSources : List Program := [program halfArguments,NLAFixedNaturalQuotient.quotientProgram 2,program halfResultArguments]

/-- The runtime half dimension is computed by the fixed subtraction loop.
There is no prepared half, division opcode or successful-loop witness input. -/
theorem half_trace (n w base cursor depth : ℕ) (s : MachineState)
    (h : EntryInputs (n+n) w base cursor depth s) :
    ∃ final, ChainExecution halfSources s (3*n+10) final ∧
      Controls (n+n) n w base 0 cursor depth final ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) := by
  let ready := run halfArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct halfArguments {s with pc:=0} rfl
  have hReady64 : ready.indices 64=n+n := by
    simp [ready,halfArguments,run,applyAssignment,value,destination,h.dimension,h.zero]
  have hiReady (i : ℕ) (hlo : 6000 ≤ i) : ready.indices i=s.indices i := by
    apply run_index_outside
    simp [halfArguments,destination]
    omega
  obtain ⟨divided,heDivide,hhDivide,hpDivide,hHalf,hRemainder,hmDivide,hrDivide,hiDivide⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_correct 2 n 0 (by decide) (by decide) {ready with pc:=0} rfl
      (by change ready.indices 64=2*n+0;omega)
  have hIndex (i : ℕ) (hlo : 6000 ≤ i) : divided.indices i=s.indices i :=
    (hiDivide i (by omega) (by omega) (by omega) (by omega)).trans (hiReady i hlo)
  let final := run halfResultArguments {divided with pc:=0}
  obtain ⟨heResult,hhResult,hpResult⟩ := program_correct halfResultArguments {divided with pc:=0} rfl
  have hFinalIndex (i : ℕ) (hlo : 6000 ≤ i) (hne : i≠6002) : final.indices i=s.indices i := by
    apply (run_index_outside halfResultArguments {divided with pc:=0} i ?_).trans (hIndex i hlo)
    simpa [halfResultArguments,destination] using hne
  have hFinalHalf : final.indices 6002=n := by simp [final,halfResultArguments,run,applyAssignment,value,destination,hHalf,hIndex 6010 (by decide),h.zero]
  have hTail := ChainExecution.cons (program halfResultArguments) [] divided final final 1 0 heResult hhResult (ChainExecution.nil final)
  have hMiddle := ChainExecution.cons (NLAFixedNaturalQuotient.quotientProgram 2) _ ready divided final (3*n+5) _ heDivide hhDivide hTail
  have hAll := ChainExecution.cons (program halfArguments) _ s ready final 1 _ heArgs hhArgs hMiddle
  refine ⟨final,?_,?_,?_,?_,?_⟩
  · convert hAll using 1 <;> simp [halfSources] <;> omega
  · constructor
    · exact ⟨(hFinalIndex 6000 (by decide) (by decide)).trans h.dimension,hFinalHalf,
        (hFinalIndex 6004 (by decide) (by decide)).trans h.width,
        (hFinalIndex 6003 (by decide) (by decide)).trans h.base_eq,
        (hFinalIndex 6010 (by decide) (by decide)).trans h.zero,
        (hFinalIndex 6012 (by decide) (by decide)).trans h.two⟩
    · exact (hFinalIndex 6001 (by decide) (by decide)).trans h.stage_eq
    · exact (hFinalIndex 6005 (by decide) (by decide)).trans h.cursor_eq
    · exact (hFinalIndex 6006 (by decide) (by decide)).trans h.depth_eq
    · exact (hFinalIndex 6011 (by decide) (by decide)).trans h.one
  · exact (run_memory halfResultArguments _).trans (hmDivide.trans (run_memory halfArguments _))
  · exact (run_reals halfResultArguments _).trans (hrDivide.trans (run_reals halfArguments _))
  · intro i hlo;exact hFinalIndex i (by omega) (by omega)

end NLAStructuredInverseDFSHalf
