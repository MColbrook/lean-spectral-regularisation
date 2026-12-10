module

public import SpectralRegularisation.Implementation.RootRecurrentStatisticsFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

theorem selector_energy_words {a final : MachineState} {n t : ℕ} (dim : a.indices 0=n) (hn : 2≤n)
    (live : StoredSpans n a.indices) (inv : physicalW n a*physicalX n a=1)
    (ex : execute secondSelector t {a with pc:=0}=some final) (hh : Halted secondSelector final) :
    ∀ i : Fin n,
      NLAPolynomialDegree.readComplex final.memory (final.indices 114002) i.val=(columnNormSq n a i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 114003) i.val=(rowNormSq n a i:ℂ) := by
  obtain ⟨ts,b,es,hs,cs,pre,bn,fr,ap,bp,_,vals,node,mode,radius,threshold⟩:=recompute a n dim live inv
  have frame:=stats_frame dim live es hs
  let c:=input b
  obtain ⟨cn,cf,vp,cp,rp,cm,mem,regs⟩:=input_words b
  change c.indices 0=b.indices 0 at cn
  have nd:=cn.trans bn
  have endw (u x : ℕ) : x≤finalEnd u x ∧ alphaBase u x+2*u≤finalEnd u x ∧ betaBase u x+2*u≤finalEnd u x:=by
    simp only [finalEnd,pairingBase,betaBase,alphaBase,transposeBase]; omega
  have before : NLAIndividualReferenceSelectorFrontData.SourcesBefore c:=by
    refine ⟨?_,?_,?_⟩
    · rw [vp,node,nd,cf,fr];exact live.nodes.trans (endw _ _).1
    · rw [cp,nd,cf,ap,fr];exact (endw _ _).2.1
    · rw [rp,nd,cf,bp,fr];exact (endw _ _).2.2
  obtain ⟨k,s,ek,hk,ck,result⟩:=NLAIndividualReferenceSelectorRoot.program_correct c rfl (nd ▸ hn) before
  have init:=program_correct bindPorts {b with pc:=0} rfl
  have one:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ek
  have oneH:=halted_sequence (program bindPorts) _ s hk
  have two:=execute_sequence _ _ _ _ _ _ _ es hs one
  have twoH:=halted_sequence statsCode portSelector _ oneH
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex two hh twoH).2
  rw [eq]
  intro i
  have preserve (base : ℕ) (bound : base+2*n≤c.indices 31) : NLAPolynomialDegree.readComplex s.memory base i.val=
      NLAPolynomialDegree.readComplex c.memory base i.val:=by
    apply Complex.ext
    · exact result.cache.stable.memory _ (Or.inl (by have:=i.isLt;omega))
    · exact result.cache.stable.memory _ (Or.inl (by have:=i.isLt;omega))
  have a2:=result.cache.stable.metadata 114002 (by unfold NLAIndividualReferenceSelectorWeightData.PublicIndex;decide)
  have a3:=result.cache.stable.metadata 114003 (by unfold NLAIndividualReferenceSelectorWeightData.PublicIndex;decide)
  change NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=_ ∧ NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=_
  rw [a2,a3,preserve _ (nd ▸ before.alpha),preserve _ (nd ▸ before.beta),mem,cp,rp]
  exact ⟨(vals i).1,(vals i).2.1⟩
end NLARootRecurrentSelector
end
