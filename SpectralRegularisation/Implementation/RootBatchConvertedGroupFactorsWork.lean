module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionFinalAdjointWork
public import SpectralRegularisation.Implementation.RootBatchConstructGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAUniformMatrixScheduler
  NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorCompactedProgram

def groupAdjointSources : List Program:=[program NLALocalIterationLowNumeratorCompactionFinalAdjoint.assignments,NLALocalIterationLowAdjointProgram.adjointProgram]
def groupAdjointSize :=programSize groupAdjointSources
def groupAdjoint :=chainCode groupAdjointSources 0 groupAdjointSize++[.halt]
def factorPorts : List Assignment:=[.literal 132600 0,.add 132852 119000 132600,.add 132853 119018 132600,
  .add 132854 119040 132600,.add 132780 119036 132600,.add 132754 119010 132600,.add 143000 119001 132600,.add 31 119039 132600]
def convertAndPublish :=sequenceProgram groupAdjoint (program factorPorts)
def prepareGroupFactor :=sequenceProgram compactedProgram convertAndPublish

theorem adjoint_halts (s : MachineState) (pc : s.pc=groupAdjointSize) : Halted groupAdjoint s := by
  have h:=instruction_at_prefix (chainCode groupAdjointSources 0 groupAdjointSize) [] .halt
  simpa only [Halted,groupAdjoint,pc,groupAdjointSize,programSize,chainCode_length] using h

theorem factor_spans (rows r F : ℕ) :
    F≤finalAdjBuffer rows r F ∧ finalAdjBuffer rows r F≤finalBasis rows r F ∧
    compactCoefficients rows r F+2*r*r≤finalAdjBuffer rows r F ∧
    finalBasis rows r F+2*rows*r≤F+NLALocalIterationLowNumeratorInitializationProgram.arenaWords rows r := by
  unfold finalBasis finalAdjBuffer compactNorms compactCoefficients compactBasisStar coefficientPlain squareAdjBuffer
    coefficientTempStar normalizedStar NLALocalIterationLowNumeratorLayout.normalized NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain transposeBuffer NLALocalIterationLowNumeratorLayout.projection NLALocalIterationLowNumeratorLayout.input NLALocalIterationLowNumeratorLayout.norms
    coefficientStar basisStar reserve NLALocalIterationLowNumeratorInitializationProgram.arenaWords
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> omega

theorem convert_factor (a f : MachineState) (q : ℕ) (res : Result a q f) :
    ∃ t g,execute convertAndPublish t {f with pc:=0}=some g ∧ Halted convertAndPublish g ∧
      t≤NLALocalIterationLowAdjointProgram.clock q (a.indices 0)+16 ∧
      g.indices 132852=a.indices 0 ∧ g.indices 132853=q ∧ g.indices 143000=a.indices 1 ∧ g.indices 132754=a.indices 15 ∧
      g.indices 31=a.indices 31+NLALocalIterationLowNumeratorInitializationProgram.arenaWords (a.indices 0) (a.indices 1) ∧
      g.indices 132854+2*((a.indices 0)*q)≤g.indices 31 ∧ g.indices 132780+2*(a.indices 1)*(a.indices 1)≤g.indices 31 ∧
      (∀ i<a.indices 0,∀ k<q,NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)=generatedBasis a f i k) ∧
      (∀ k<q,∀ j<a.indices 1,NLAPolynomialDegree.readComplex g.memory (g.indices 132780) (k*a.indices 1+j)=generatedThin a f k j) ∧
      (∀ x,x<a.indices 31 → g.memory x=f.memory x) := by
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
  have memo : last.memory=v.memory:=run_memory _ _
  obtain ⟨old,b2,hspan,uspan⟩:=factor_spans (a.indices 0) (a.indices 1) (a.indices 31)
  have qle:=res.factors.rank_bound.trans (min_le_right ..)
  have smaller:=Nat.mul_le_mul_left (a.indices 0) qle
  have keep (x : ℕ) (hx : x<finalAdjBuffer (a.indices 0) (a.indices 1) (a.indices 31)) : v.memory x=f.memory x :=
    post.memory x (Or.inl hx) (Or.inl (hx.trans_le b2))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ built halted setup,halted_sequence _ _ _ hs,by change ta+1+8≤_;omega,
    rows,rank,width,src,front,?_,?_,?_,?_,?_⟩
  · change last.indices 132854+2*((a.indices 0)*q)≤last.indices 31;rw [ordinary,front];rw [Nat.mul_assoc] at uspan;omega
  · change last.indices 132780+2*(a.indices 1)*(a.indices 1)≤last.indices 31;rw [coeff,front];omega
  · intro i hi k hk;change NLAPolynomialDegree.readComplex last.memory (last.indices 132854) _=_
    rw [memo,ordinary];exact post.words ⟨i,hi⟩ ⟨k,hk⟩
  · intro k hk j hj;change NLAPolynomialDegree.readComplex last.memory (last.indices 132780) _=_
    rw [memo,coeff]
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ keep
    have row : k*a.indices 1+a.indices 1≤a.indices 1*a.indices 1:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (hk.trans_le qle)
    rw [Nat.mul_assoc] at hspan;omega
  · intro x hx;exact (congrFun memo x).trans (keep x (hx.trans_le old))
end NLARootBatch.Packed
end
