module

public import SpectralRegularisation.Implementation.RootRecoveryEntryWork

@[expose] public section

/-! Same-code precision metadata strengthening. ROOT authored the original
smallProgram_correct proof; its checked composition and post construction are
copied with explicit attribution and zero repeated credit. New content proves
from actual finite instruction syntax that the handoff keeps slot33309, then
retains the genuine precision value computed by RootSmallPreparation. Frozen
original sources/objects are unchanged; no precision output is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSmallRecoveryMetadata
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLARootPrecisionProgram NLARootRecursiveFrames
  NLARootRadiusEndpoints NLAAnnulusQueryNumerics NLARootRecoveryEntry
open scoped BigOperators

theorem handoff_keeps_precision (radix : ℕ) :
    programKeepsIndex (NLARootQueryRecoveryHandoff.handoffProgram radix) 33309 := by
  simp [programKeepsIndex,NLARootQueryRecoveryHandoff.handoffProgram,
    NLARootQueryRecoveryHandoff.handoffSources,NLARootQueryRecoveryHandoff.captureAssignments,
    NLARootQueryRecoveryHandoff.circleProgram,NLARootQueryRecoveryHandoff.frontierAssignments,
    NLARootOuterAllocation.allocationProgram,NLARootOuterAllocation.allocationSources,
    NLARootOuterAllocation.setupAssignments,NLARootOuterAllocation.finishAssignments,
    NLANaturalCeilLog.ceilLogProgram,NLANaturalIndexCode.program,NLANaturalIndexCode.code,
    NLANaturalIndexCode.instruction,chainCode,relocateInstruction,Instruction.indexDestination]

theorem handoff_preserves_precision (radix ticks : ℕ) (s u : MachineState)
    (hRun : execute (NLARootQueryRecoveryHandoff.handoffProgram radix) ticks s=some u) :
    u.indices 33309=s.indices 33309 :=
  execute_keeps_index _ 33309 ticks s u (handoff_keeps_precision radix) hRun

theorem smallProgram_correct_with_precision (radix m b source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ roots : Fin m → ℂ,∃ centre radius,∃ k tag ticks final,
      execute (smallProgram radix) ticks initial=some final ∧ Halted (smallProgram radix) final ∧
      final.pc=smallSize radix ∧ ticks ≤ smallClock radix m b ∧
      SmallOutput radix m b source arena p roots centre radius k tag initial final ∧
      final.indices 33309=precisionB m b := by
  obtain ⟨roots,centre,tq,queried,hQuery,hQueryHalt,hQueryPc,hQueryClock,hOutput⟩:=
    NLARootSmallPreparationExecution.preparationProgram_correct radix m b source arena hRadix hm hSmall
      p hMonic hDegree hDisk hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  let k:=queried.indices 1
  let tag:=queried.indices 3
  let radius:=queried.registers 2
  have hNonzero : queried.indices 3≠0 := by rcases hOutput.success with h|h <;> omega
  have hSplit:=successful_split m (precisionB m b) 1 (m-1) (fun i => ‖roots i-centre‖)
    (max (1+‖centre‖) (4*threshold (precisionB m b))) queried hOutput.query.geometric hNonzero
  obtain ⟨result,hHandoff,hHandoffHalt,hHandoffPc,hDegreeArg,hInner,hBitsArg,hSourceArg,hTagArg,
    hArenaArg,hFront,hLower,hQueryBefore,hCentre,hRadius,hCache,hMemory,hIndex,hReal⟩:=
    NLARootQueryRecoveryHandoff.handoffProgram_correct radix m b source arena arena (precisionB m b)
      (initial.indices 5) (initial.indices 33000) k tag centre radius {queried with pc:=0} rfl
      hOutput.cache hOutput.query_degree hOutput.query_arena hOutput.query_budget rfl rfl hOutput.query.centre rfl
  let ticks:=tq+1+(3*Nat.clog 2 (precisionB m b+9)+35+1+0)
  have hTrace : ChainExecution (smallSources radix) initial ticks result :=
    ChainExecution.cons _ _ _ _ _ _ _ hQuery hQueryHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hHandoff hHandoffHalt (ChainExecution.nil result))
  let final : MachineState:={result with pc:=smallSize radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (smallProgram radix) ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] (smallSize radix)
    simpa [smallProgram,smallSources,hInitial] using h
  refine ⟨roots,centre,radius,k,tag,ticks,final,hAll,small_halted radix final rfl,rfl,?_,?_,?_⟩
  · dsimp [ticks,smallClock]
    omega
  · refine ⟨hOutput.query.factor,hOutput.query.unit,hOutput.centre_bound,hSplit,hDegreeArg,hInner,
      hBitsArg,hSourceArg,hTagArg,hArenaArg,hFront,hSeparate.trans hLower,hQueryBefore,hCentre,hRadius,
      hCache,?_,?_,?_,?_,?_⟩
    · intro j hj
      change readComplex result.memory source j=p.coeff j
      rw [hMemory]
      exact hOutput.query.words j hj
    · exact (hReal 6000 (by simp)).trans hOutput.eta
    · intro x hx
      exact (congrFun hMemory x).trans (hOutput.memory_frame x hx)
    · intro i hi
      exact (hIndex i hi).trans (hOutput.index_frame i hi)
    · intro i hi
      exact (hReal i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans (hOutput.real_frame i hi)

  · exact (handoff_preserves_precision radix _ _ _ hHandoff).trans hOutput.budget

end NLARootSmallRecoveryMetadata
end
