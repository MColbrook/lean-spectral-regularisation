module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGroupFactorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAUniformMatrixScheduler
  NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorCompactedProgram NLARootIndividualReference

/-- Retain the two output addresses from convert_factor's checked adjoint
chain and port projection, for writing the descriptor below these arrays. -/
theorem converted_factor_locations (a f : MachineState) (q : ℕ) (res : Result a q f) :
    ∃ t g,execute convertAndPublish t {f with pc:=0}=some g ∧ Halted convertAndPublish g ∧
      g.indices 132854=finalBasis (a.indices 0) (a.indices 1) (a.indices 31) ∧
      g.indices 132780=compactCoefficients (a.indices 0) (a.indices 1) (a.indices 31) := by
  let b:={f with pc:=0}
  obtain ⟨ta,v,chain,time,post⟩:=NLALocalIterationLowNumeratorCompactionFinalAdjoint.adjointChain_correct a (a.indices 1) q b
    (res.core.output_pc 0) (res.factors.rank_bound.trans (min_le_right ..))
  let g:={v with pc:=groupAdjointSize}
  have built : execute groupAdjoint ta b=some g:=NLARootChargedChainEndpoint.chain_executes groupAdjointSources groupAdjointSize
    (by simp [groupAdjointSources]) b v ta rfl chain
  have halted : Halted groupAdjoint g:=adjoint_halts g rfl
  let c:={g with pc:=0}
  obtain ⟨setup,hs,_⟩:=NLANaturalIndexCode.program_correct factorPorts c rfl
  let last:=run factorPorts c
  have ports : last.indices 132852=a.indices 0 ∧ last.indices 132853=q ∧ last.indices 143000=a.indices 1 ∧
      last.indices 132754=a.indices 15 ∧ last.indices 31=a.indices 31+NLALocalIterationLowNumeratorInitializationProgram.arenaWords (a.indices 0) (a.indices 1) ∧
      last.indices 132854=finalBasis (a.indices 0) (a.indices 1) (a.indices 31) ∧
      last.indices 132780=compactCoefficients (a.indices 0) (a.indices 1) (a.indices 31):=by
    simp [last,run,factorPorts,applyAssignment,destination,value,c,g,post.rows,post.active,post.width,post.source,post.frontier,post.final_basis,post.compact_coefficients]
  obtain ⟨rows,rank,width,src,front,ordinary,coeff⟩:=ports
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ built halted setup,halted_sequence _ _ _ hs,ordinary,coeff⟩

theorem ordinary_factor_freshness (a g : MachineState) (pc : a.pc=0) (t : ℕ)
    (input : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31)
    (trace : execute prepareGroupFactor t a=some g) (halt : Halted prepareGroupFactor g) :
    a.indices 31≤g.indices 132854 ∧ a.indices 31≤g.indices 132780 := by
  obtain ⟨u,f,q,e,h,_,_,_,_,_,res⟩:=construct_group_factors_with_output a pc input
  obtain ⟨v,z,run,stop,ub,hb⟩:=converted_factor_locations a f q res
  have both:=execute_sequence _ _ _ _ _ _ _ e h run
  have done:=halted_sequence compactedProgram convertAndPublish z stop
  have eq:= (execute_halted_trace_unique prepareGroupFactor _ _ _ _ _ trace both halt done).2
  subst g
  change a.indices 31≤z.indices 132854 ∧ a.indices 31≤z.indices 132780
  rw [ub,hb]
  have x:=factor_spans (a.indices 0) (a.indices 1) (a.indices 31)
  refine ⟨x.1.trans x.2.1,?_⟩
  unfold compactCoefficients compactBasisStar coefficientPlain squareAdjBuffer coefficientTempStar normalizedStar
    NLALocalIterationLowNumeratorLayout.normalized NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain
    transposeBuffer NLALocalIterationLowNumeratorLayout.projection NLALocalIterationLowNumeratorLayout.input
    NLALocalIterationLowNumeratorLayout.norms coefficientStar basisStar reserve
  omega
end NLARootBatch.Packed
end
