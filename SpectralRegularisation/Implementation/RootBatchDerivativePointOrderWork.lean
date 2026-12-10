module

public import SpectralRegularisation.Implementation.RootBatchPhysicalCauchyDerivativeTableWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyPointExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAlgebra
open NLALocalIterationCauchyMatrixData NLABalancedRecoveryStageSequence
theorem point_sources_after_matrix {initial middle:MachineState} (h:NLALocalIterationCauchyMatrixData.Result initial middle):
    NLALocalIterationCauchyPointData.SourcesBefore middle:=by
  let n:=NLALocalIterationCauchyWeightsData.order initial
  let r:=NLALocalIterationCauchyWeightsData.rightRank initial
  let s:=NLALocalIterationCauchyWeightsData.leftRank initial
  let m:=NLALocalIterationCauchyWeightsData.queries initial
  let B:=NLALocalIterationCauchyWeightsData.frontier initial
  have mono:=NLALocalIterationCauchyMatrixLayout.arenaAfter_ge n m (scratchBase n r s m B) (r*s)
  change B+4*m*r*s≤finalEnd n r s m B at mono
  constructor
  · change middle.indices 15+2*(middle.indices 1*middle.indices 2)*middle.indices 0≤middle.indices 31
    rw [h.value_pointer,h.left_rank,h.right_rank,h.query_count,h.arena]
    change B+2*(s*r)*m≤finalEnd n r s m B
    calc _ ≤B+4*m*r*s:=by nlinarith only [Nat.zero_le (m*r*s)]
         _ ≤_:=mono
  · change middle.indices 16+2*(middle.indices 1*middle.indices 2)*middle.indices 0≤middle.indices 31
    rw [h.derivative_pointer,h.left_rank,h.right_rank,h.query_count,h.arena]
    change B+2*m*r*s+2*(s*r)*m≤finalEnd n r s m B
    calc _ =B+4*m*r*s:=by ring
         _ ≤_:=mono
def pointOrderedDerivatives:=sequenceProgram NLALocalIterationCauchyMatrixProgram.matrixProgram NLALocalIterationCauchyPointProgram.pointProgram
theorem point_ordered_derivatives {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (away:∀ i j,z i≠D.eigenvals j)
    (a:MachineState) (pc:a.pc=0) (args:DerivativeInputs D z a):
    ∃ t f,execute pointOrderedDerivatives t a=some f ∧ Halted pointOrderedDerivatives f ∧
      t≤NLALocalIterationCauchyMatrixRuntime.rateConstant*r*s*(n+n+4)*(NLAFFTClientScalarLogBounds.logSize (n+n+4))^5+6*s+37+
        43*(s*r*n+n+1)+36 ∧
      (∀ (α:Fin s) (β:Fin r) (i:Fin n),NLAPolynomialDegree.readComplex f.memory (f.indices 16) ((s*r)*i.val+(α.val*r+β.val))=
        interactionDerivative D.eigenvals (z i) D.Q D.S α β) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,114000≤k → f.indices k=a.indices k) ∧ ∀ k,32≤k → f.registers k=a.registers k:=by
  obtain ⟨t,b,first,st,tc,h,jet⟩:=actual_cauchy_derivatives D z away a pc args
  let c:={b with pc:=0}
  have source:NLALocalIterationCauchyPointData.SourcesBefore c:=⟨(point_sources_after_matrix h).values,(point_sources_after_matrix h).derivatives⟩
  obtain ⟨u,f,second,sh,_,uc,data⟩:=NLALocalIterationCauchyPointExecution.pointProgram_correct c rfl source
  have dim:NLALocalIterationCauchyPointData.queries c=n:=h.query_count.trans args.queries
  have left:NLALocalIterationCauchyPointData.leftRank c=s:=h.left_rank.trans args.leftRank
  have right:NLALocalIterationCauchyPointData.rightRank c=r:=h.right_rank.trans args.rightRank
  have before:a.indices 31≤b.indices 31:=by
    have hx:=(point_sources_after_matrix h).values
    change b.indices 15+_≤b.indices 31 at hx
    rw [h.value_pointer] at hx
    exact (Nat.le_add_right _ _).trans hx
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first st second,halted_sequence _ _ _ sh,?_,?_,?_,?_,?_⟩
  · rw [dim,left,right] at uc
    have ub:=NLAOrdinaryRectangularTransposeExecution.transposeClock_le_linear (s*r) n
    unfold NLALocalIterationCauchyPointProgram.clock NLALocalIterationCauchyPointProgram.entries at uc
    omega
  · intro α β i
    have hidx:=NLALocalIterationCauchyMatrixLayout.entry_lt r s α.val β.val α.isLt β.isLt
    have it:=data.derivatives i.val (dim.symm ▸ i.isLt) (α.val*r+β.val)
      (by rw [left,right];unfold NLALocalIterationCauchyPointProgram.entries;simpa only [Nat.mul_comm s r] using hidx)
    rw [dim,left,right] at it
    rw [Nat.mul_comm n (α.val*r+β.val)] at it
    exact it.trans (jet α β i)
  · intro x hx;exact (data.memory x (Or.inl (hx.trans_le before))).trans (h.memory x (Or.inl hx))
  · intro k hk;exact (data.indices k (by omega) (Or.inr (by omega))).trans (h.indices k (by omega) (Or.inr (by omega)) (Or.inr (by omega)))
  · intro k hk;exact (data.registers k hk).trans (h.registers k hk)
end NLARootBatch.Pairing
end
