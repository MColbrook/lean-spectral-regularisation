module

public import SpectralRegularisation.Implementation.RootRecurrentStatisticsFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

theorem selector_frame {a final : MachineState} {n t : ℕ} (dim : a.indices 0=n) (hn : 2≤n)
    (live : StoredSpans n a.indices) (inv : physicalW n a*physicalX n a=1)
    (ex : execute secondSelector t {a with pc:=0}=some final) (hh : Halted secondSelector final) : Frame a final := by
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
  have pre31 : c.indices 31=b.indices 31:=cf
  have preserved (i : ℕ) (hi : referencePort i) : c.indices i=b.indices i:=by
    simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have pub (i : ℕ) (hi : referencePort i) : NLAIndividualReferenceSelectorWeightData.PublicIndex i:=by
    simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold NLAIndividualReferenceSelectorWeightData.PublicIndex <;> decide
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have old : j<c.indices 31:=by rw [pre31];exact hj.trans_le frame.grows
    exact (result.cache.stable.memory j (Or.inl old)).trans ((congrFun mem j).trans (pre j hj))
  · change a.indices 31≤s.indices 31
    rw [result.cache.stable.frontier,pre31]
    have := frame.grows;omega
  · intro i hi
    exact (result.cache.stable.metadata i (pub i hi)).trans ((preserved i hi).trans (frame.ports i hi))

theorem read_after_selector {a f : MachineState} {n : ℕ} (h : Frame a f) (live : StoredSpans n a.indices) :
    physicalB n f=physicalB n a ∧ physicalE n f=physicalE n a ∧ physicalX n f=physicalX n a ∧
    physicalW n f=physicalW n a ∧ physicalValues n f=physicalValues n a := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold physicalB;rw [h.ports 120001 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ h.old_memory (by simpa only [Nat.mul_assoc] using live.current)
  · unfold physicalE;rw [h.ports 118000 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ h.old_memory (by simpa only [Nat.mul_assoc] using live.proxy)
  · unfold physicalX;rw [h.ports 120002 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ h.old_memory (by simpa only [Nat.mul_assoc] using live.right)
  · unfold physicalW;rw [h.ports 120003 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ h.old_memory (by simpa only [Nat.mul_assoc] using live.inverse)
  · unfold physicalValues;rw [h.ports 120004 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix _ _ _ _ _ h.old_memory live.nodes

end NLARootRecurrentSelector
end
