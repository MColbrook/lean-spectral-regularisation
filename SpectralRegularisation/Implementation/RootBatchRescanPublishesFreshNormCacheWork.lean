module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork
public import SpectralRegularisation.Implementation.RootTracedSecondSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData NLARootRecurrentSelector
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence
  NLARootBatch.ReferencePrecision

/-- The squared W-row norm remains in the physically published score-cache
input array, throughout the real second-selector computation. -/
theorem rescan_publishes_new_row_storage {a final : MachineState} {n t : ℕ}
    (dim : a.indices 0=n) (hn : 2≤n) (live : StoredSpans n a.indices)
    (inv : physicalW n a*physicalX n a=1)
    (ex : execute secondSelector t {a with pc:=0}=some final) (hh : Halted secondSelector final) :
    a.indices 31≤final.indices 114003 ∧ final.indices 114003+2*n≤final.indices 31 ∧
    ∀ i : Fin n, final.memory (final.indices 114003+2*i.val)=(rowLength (physicalW n a) i)^2 := by
  obtain ⟨ts,b,es,hs,_,_,bn,fr,ap,bp,_,vals,node,_,_,_⟩:=recompute a n dim live inv
  let c:=input b
  obtain ⟨cn,cf,vp,cp,rp,_,mem,_⟩:=input_words b
  change c.indices 0=b.indices 0 at cn
  have nd:=cn.trans bn
  have endw (u x : ℕ) : x≤finalEnd u x ∧ alphaBase u x+2*u≤finalEnd u x ∧ betaBase u x+2*u≤finalEnd u x:=by
    simp only [finalEnd,pairingBase,betaBase,alphaBase,transposeBase]; omega
  have before : NLAIndividualReferenceSelectorFrontData.SourcesBefore c:=by
    refine ⟨?_,?_,?_⟩
    · rw [vp,node,nd,cf,fr];exact live.nodes.trans (endw _ _).1
    · rw [cp,nd,cf,ap,fr];exact (endw _ _).2.1
    · rw [rp,nd,cf,bp,fr];exact (endw _ _).2.2
  obtain ⟨k,s,ek,hk,_,result⟩:=NLAIndividualReferenceSelectorRoot.program_correct c rfl (nd ▸ hn) before
  have init:=program_correct bindPorts {b with pc:=0} rfl
  have one:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ek
  have hh1:=halted_sequence (program bindPorts) _ s hk
  have two:=execute_sequence _ _ _ _ _ _ _ es hs one
  have hh2:=halted_sequence statsCode portSelector _ hh1
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex two hh hh2).2
  rw [eq]
  change a.indices 31≤s.indices 114003 ∧ s.indices 114003+2*n≤s.indices 31 ∧ _
  have ptr : s.indices 114003=c.indices 114003:=result.cache.stable.metadata 114003 (by unfold NLAIndividualReferenceSelectorWeightData.PublicIndex; decide)
  have span : c.indices 114003+2*n≤c.indices 31 := by rw [rp,cf,bp,fr];exact (endw _ _).2.2
  constructor
  · rw [ptr,rp,bp];simp [betaBase,alphaBase,transposeBase] <;> omega
  constructor
  · rw [ptr,result.cache.stable.frontier];omega
  · intro i
    change s.memory (s.indices 114003+2*i.val)=_
    rw [ptr,result.cache.stable.memory _ (Or.inl (by have := i.isLt;omega)),rp,mem]
    have h:=congrArg Complex.re (vals i).2.1
    simp only [NLAPolynomialDegree.readComplex,Complex.ofReal_re] at h
    change b.memory (b.indices 16+2*i.val)=rowNormSq n a i at h
    rw [h]
    simp only [rowLength,EuclideanSpace.norm_sq_eq,rowNormSq,Complex.sq_norm]

end NLARootBatch.ReferenceTransport
end
