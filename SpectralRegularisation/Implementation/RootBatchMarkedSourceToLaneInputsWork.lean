module

public import SpectralRegularisation.Implementation.RootBatchAllocateAndBoundCofactorsWork
public import SpectralRegularisation.Implementation.RootBatchTargetLaneInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLAResolventVectorAlgebra NLAResolventTrueVectors NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
structure MarkedCofactorSources {n r s m:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (ids:Fin m→Fin n)
    (a:MachineState):Prop where
  dimension:a.indices 177003=n
  count:a.indices 107700=m
  rightWidth:a.indices 181210=r
  leftWidth:a.indices 181211=s
  rawR:a.indices 113711+2*(r*n)≤a.indices 31
  rawL:a.indices 113712+2*(n*s)≤a.indices 31
  R:∀ k i,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)
  L:∀ i k,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k
  normLive:∀ side:Bool,a.indices (normBasePort side)+2*n≤a.indices 31
  measured:∀ (side:Bool) (i:Fin n),squaredNormEstimate (a.memory (a.indices (normBasePort side)+2*i.val))
    (actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side)
  labelsLive:a.indices 130857+2*m≤a.indices 31
  labels:∀ j:Fin m,a.memory (a.indices 130857+2*j.val)=((ids j).val:ℝ)
theorem allocate_target_lane_inputs {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n}
    {a:MachineState} (pc:a.pc=0) (input:MarkedCofactorSources D z pick ids a):
    ∃ f,execute allocateAndBoundTargets 35 a=some f ∧ Halted allocateAndBoundTargets f ∧ CompactTargetAllocation a f ∧
      f.memory=a.memory ∧
      ∀ side:Bool,TargetLaneInputs D z pick ids side (targetEnvelope n (a.indices 91010)) (a.indices 31) f:=by
  obtain ⟨f,go,done,alloc,exp,mem,_,ix⟩:=allocate_and_bound_targets a pc
  refine ⟨f,go,done,alloc,mem,?_⟩
  intro side
  have size:f.indices 177003=n:=(ix _ (by decide)).trans input.dimension
  have rp:f.indices 113711=a.indices 113711:=ix _ (by decide)
  have lp:f.indices 113712=a.indices 113712:=ix _ (by decide)
  have norm:f.indices (normBasePort side)=a.indices (normBasePort side):=ix _ (by cases side <;> decide)
  refine ⟨size,alloc.rightWidth.trans input.rightWidth,alloc.leftWidth.trans input.leftWidth,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [input.dimension] at exp
  · rw [rp];exact input.rawR
  · rw [lp];exact input.rawL
  · intro k i;rw [mem,rp];exact input.R k i
  · intro i k;rw [mem,lp];exact input.L i k
  · rw [norm];exact input.normLive side
  · intro i;rw [mem,norm];exact input.measured side i
  · rw [alloc.labels];exact input.labelsLive
  · intro j;rw [mem,alloc.labels];exact input.labels j
  · have shape:=allocated_target_lane_layout alloc side
    rw [input.dimension,input.count] at shape
    cases side
    · change TargetLaneLayout n m (a.indices 181210) _ false f at shape;rw [input.rightWidth] at shape;exact shape
    · change TargetLaneLayout n m (a.indices 181211) _ true f at shape;rw [input.leftWidth] at shape;exact shape
end NLARootBatch.Packed
end
