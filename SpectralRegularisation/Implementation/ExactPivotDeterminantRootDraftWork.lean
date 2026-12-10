module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantOuterLoopDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantCopyFrameDraftWork

@[expose] public section

/-! Whole ordinary exact determinant execution and caller. The same fixed 137-entry code
handles empty/singular/nonzero-pivot cases. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

theorem determinantProgram_correct (k source arena : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hK : initial.indices 0=k) (hS : initial.indices 15=source)
    (hA : initial.indices 17=arena) (hSeparate : source+2*k*k≤arena) :
    ∃ ticks final,execute determinantProgram ticks initial=some final ∧
      ticks≤clock k ∧ DivisionsDefined determinantProgram initial ticks ∧
      DeterminantResult k source arena initial final := by
  obtain ⟨ready,hSetup,hInvariant⟩:=setup_pivot_invariant k source arena initial hp hK hS hA hSeparate
  obtain ⟨tail,final,hLoop,hTailClock,hResult⟩:=outer_pivot_loop k source arena 0 1 initial ready hInvariant
  have hRun : execute determinantProgram ((14*k*k+17)+tail) initial=some final := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hLoop
  refine ⟨(14*k*k+17)+tail,final,hRun,?_,successful_execution_divisions_defined _ _ _ _ hRun,hResult⟩
  have hTotal:=stages_le_cubic_clock k
  unfold copyClock at hTotal
  simp only [Nat.sub_zero] at hTailClock
  nlinarith

theorem determinantStandalone : StandaloneClaim := by
  intro k source arena initial hp hK hS hA hSeparate
  obtain ⟨ticks,final,hRun,hClock,hDomain,hResult⟩:=
    determinantProgram_correct k source arena initial hp hK hS hA hSeparate
  exact ⟨ticks,final,hRun,hResult.halted,hClock,hDomain,hResult.value,hResult.order,
    hResult.output,hResult.frontier,hResult.memory,hResult.indices,hResult.reals⟩

theorem determinantCaller : CallerClaim := by
  intro before after stop k source arena initial hp hK hS hA hSeparate
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,out,hRun,hHalt,hClock,hDomain,hValue,hOrder,hOutput,hFront,hMemory,hIndex,hReal⟩:=
    determinantStandalone k source arena start rfl hK hS hA hSeparate
  have hEmbed:=embedProgram_execute before determinantProgram after stop ticks start out hRun
  have hStart : relocateState before.length start=initial := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  rw [hStart] at hEmbed
  let final:=relocateState before.length out
  refine ⟨ticks,final,hEmbed,embedProgram_halt_target before determinantProgram after stop out hHalt,
    hClock,successful_execution_divisions_defined _ _ _ _ hEmbed,hValue,hOrder,hOutput,hFront,hMemory,hIndex,hReal⟩

end NLAExactPivotDeterminantDraft
