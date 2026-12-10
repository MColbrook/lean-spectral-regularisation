module

public import SpectralRegularisation.Implementation.LocalIterationImplicitRootGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationImplicitRootExecutionWork

@[expose] public section

/-! Actual precision counter followed by the complete charpoly/root program.
The incoming bit register is unrestricted. Stored geometry is the only
internal matrix/layout premise; no trace, root list or cost is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationImplicitReference
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALocalIterationImplicitReference NLALocalIterationImplicitReference
  NLALocalIterationPreciseRootProgram
open NLALocalIterationImplicitReference

theorem result_output_pc {initial final : MachineState}
    (h : NLALocalIterationImplicitReference.Result initial final) (pc : ℕ) :
    NLALocalIterationImplicitReference.Result initial {final with pc:=pc} :=
  ⟨h.dimension,h.width,h.precision,h.metadata,h.delta,h.coefficient_pointer,h.coefficient_end,
    h.nodes_pointer,h.root_pointer,h.frontier,h.published_frontier,h.coefficients,h.roots,
    h.memory_prefix,h.index_frame,h.real_frame⟩

theorem rootProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hGeometry : Geometry initial) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      final.pc=size ∧ Result (prepared initial) final ∧
      final.indices 4500=NLALocalIterationRootPrecisionProgram.requestedBits
        (order initial) (initial.indices 91010) ∧
      final.indices 98008=NLALocalIterationRootPrecisionProgram.exponent
        (order initial) (initial.indices 91010) ∧
      (ticks:ℝ) <= timeBudget initial := by
  let rawReady:=run NLALocalIterationRootPrecisionProgram.assignments {initial with pc:=0}
  obtain ⟨heReady,hhReady,hpReady⟩:=program_correct
    NLALocalIterationRootPrecisionProgram.assignments {initial with pc:=0} rfl
  obtain ⟨tr,root,heRoot,hhRoot,hpRoot,hRoot,htRoot⟩:=
    NLALocalIterationImplicitReference.charpolyRootProgram_correct (prepared initial)
      rfl (prepared_stored initial hGeometry)
  let ticks:=13+1+(tr+1+0)
  have hTrace : ChainExecution sources initial ticks root :=
    ChainExecution.cons _ _ initial rawReady root 13 (tr+1+0) heReady hhReady
      (ChainExecution.cons _ [] rawReady root root tr 0 heRoot hhRoot (ChainExecution.nil root))
  let final:MachineState:={root with pc:=size}
  have heAll : execute rootProgram ticks initial=some final :=
    NLALocalIterationPreciseRootProgram.chain_executes initial root ticks hpc hTrace
  have hBits : root.indices 4500=NLALocalIterationRootPrecisionProgram.requestedBits
      (order initial) (initial.indices 91010) :=
    hRoot.precision.trans (NLALocalIterationRootPrecisionProgram.values {initial with pc:=0}).2
  have hT : root.indices 98008=NLALocalIterationRootPrecisionProgram.exponent
      (order initial) (initial.indices 91010) :=
    (hRoot.index_frame 98008 (by decide) (by decide) (by decide) (by decide)).trans
      (NLALocalIterationRootPrecisionProgram.values {initial with pc:=0}).1
  refine ⟨ticks,final,heAll,program_halted final rfl,rfl,result_output_pc hRoot size,hBits,hT,?_⟩
  dsimp [ticks,timeBudget,NLALocalIterationPreciseRootProgram.timeBudget]
  push_cast
  linarith

end NLALocalIterationImplicitReference
end
