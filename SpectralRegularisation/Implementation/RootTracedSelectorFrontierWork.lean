module

public import SpectralRegularisation.Implementation.RootRecurrentRawSelectorWork

@[expose] public section
/- The frontier calculation reuses the execution and meaning proof of traced_selection. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

theorem traced_selection_frontier (a : MachineState) (n : ℕ) (dim : a.indices 0=n) (hn : 2≤n)
    (live : StoredSpans n a.indices) (inv : physicalW n a*physicalX n a=1) :
    ∃ (t : ℕ) (ready out : MachineState),
      execute secondSelector t {a with pc:=0}=some out ∧ Halted secondSelector out ∧
      t ≤ 10+1000*(n+1)^2+1000*((n+1)^2+(n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      ready.indices 0=n ∧ ready.indices 114004=a.indices 114004 ∧
      ready.registers 114000=a.registers 114000 ∧ ready.registers 114001=a.registers 114001 ∧
      (∀ i : Fin n,
        NLAPolynomialDegree.readComplex ready.memory (ready.indices 114001) i.val=physicalValues n a i ∧
        NLAPolynomialDegree.readComplex ready.memory (ready.indices 114002) i.val=(columnNormSq n a i:ℂ) ∧
        NLAPolynomialDegree.readComplex ready.memory (ready.indices 114003) i.val=(rowNormSq n a i:ℂ)) ∧
      NLAIndividualReferenceSelectorWeightRoot.Result ready out ∧
      NLARootLiteralFirstSelection.SelectorMeaning ready out ∧
      out.indices 31=finalEnd n (a.indices 31)+5*n+NLAIndividualReferenceSelector.depth ready ∧
      ∃ (ts k : ℕ) (stats raw : MachineState), execute statsCode ts {a with pc:=0}=some stats ∧
        ready=input stats ∧ execute NLAIndividualReferenceSelectorProgram.selectorProgram k ready=some raw ∧
        Halted NLAIndividualReferenceSelectorProgram.selectorProgram raw ∧ raw.memory=out.memory ∧ raw.indices=out.indices := by
  obtain ⟨ts,b,es,hs,cs,pre,bn,fr,ap,bp,_,vals,node,mode,radius,threshold⟩:=recompute a n dim live inv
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
  have hh:=halted_sequence (program bindPorts) _ s hk
  have two:=execute_sequence _ _ _ _ _ _ _ es hs one
  let f:=relocateState statsCode.length (relocateState (program bindPorts).length s)
  have last : NLAIndividualReferenceSelectorWeightRoot.Result c f :=
    ⟨NLAIndividualReferenceSelectorWeightData.cache_pc_transfer result.cache f.pc,result.decision⟩
  have readNodes:=NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix (a.indices 31) (a.indices 120004) n a b pre live.nodes
  refine ⟨_,c,f,two,halted_sequence statsCode portSelector _ hh,?_,nd,cm.trans mode,
    (congrFun regs _).trans radius,(congrFun regs _).trans threshold,?_,last,
    NLARootLiteralFirstSelection.selector_actual_meanings (nd ▸ hn) before last,?_,ts,k,b,s,es,rfl,ek,hk,rfl,rfl⟩
  · rw [nd] at ck;change ts+1+(4+1+k)≤_;omega
  · intro i
    change NLAPolynomialDegree.readComplex (input b).memory ((input b).indices 114001) i.val=_ ∧ _
    rw [mem,vp,cp,rp,node]
    exact ⟨congrFun readNodes i,(vals i).1,(vals i).2.1⟩

  · change s.indices 31=finalEnd n (a.indices 31)+5*n+NLAIndividualReferenceSelector.depth c
    rw [result.cache.stable.frontier,nd,cf,fr]

end NLARootRecurrentSelector
end
