module

public import SpectralRegularisation.Implementation.RootTracedSecondSelectionWork
public import SpectralRegularisation.Implementation.RootReselectFinalArraysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1500
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

/-- A fresh statistics pass works after any physically stored reference. -/
theorem scan_reference_again (p : Parameters) (A : CMatrix p.n) (code : Program) (s last : MachineState) (t : ℕ)
    (ex : execute code t {s with pc:=0}=some last) (hh : Halted code last)
    (threshold : s.registers 114001=if p.n<1048576 then Qterm p else Q p)
    (dim : last.indices 0=p.n) (live : StoredSpans p.n last.indices)
    (near : ‖physicalB p.n last-A‖<p.delta) (cap : ‖physicalB p.n last‖≤2)
    (wx : physicalW p.n last*physicalX p.n last=1) (xw : physicalX p.n last*physicalW p.n last=1)
    (diag : physicalB p.n last=physicalX p.n last*diagonal (physicalValues p.n last)*physicalW p.n last)
    (inj : Function.Injective (physicalValues p.n last)) :
    ∃ (v : ℕ) (ready f : MachineState),
      execute (sequenceProgram (guarded code) secondSelector) (5+1+t+1+4+1+v) {s with pc:=0}=some f ∧
      Halted (sequenceProgram (guarded code) secondSelector) f ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      ready.indices 0=p.n ∧ ready.indices 114004=s.indices 114004 ∧ ready.registers 114000=s.registers 114000 ∧
      ready.registers 114001=s.registers 114001 ∧ NLAIndividualReferenceSelectorWeightRoot.Result ready f ∧
      (∀ i : Fin p.n,NLAIndividualReferenceSelector.score ready i=
        (‖basisProjector (physicalX p.n f) (physicalW p.n f) i‖/NLASpectralBounds.nearestGap (physicalValues p.n f) i)^2) ∧
      (f.indices 114013=0 → CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f)) :=by
  obtain ⟨b,eb,hb,mem,rr,tt,mm,_,ix⟩:=guarded_run code s last t ex hh
  have phasePort (i : ℕ) (hi : i ∈ [0,31,120001,120002,120003,120004,118000]) : b.indices i=last.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply ix <;> omega
  have d0:=(phasePort 0 (by decide)).trans dim
  have spans : StoredSpans p.n b.indices:=by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rw [phasePort _ (by decide),phasePort 31 (by decide)]
    exacts [live.current,live.right,live.inverse,live.nodes,live.proxy]
  have B : physicalB p.n b=physicalB p.n last:=by unfold physicalB;rw [mem,phasePort 120001 (by decide)]
  have X : physicalX p.n b=physicalX p.n last:=by unfold physicalX;rw [mem,phasePort 120002 (by decide)]
  have W : physicalW p.n b=physicalW p.n last:=by unfold physicalW;rw [mem,phasePort 120003 (by decide)]
  have V : physicalValues p.n b=physicalValues p.n last:=by unfold physicalValues;rw [mem,phasePort 120004 (by decide)]
  have left : physicalW p.n b*physicalX p.n b=1:=by rw [W,X,wx]
  obtain ⟨v,r,f,ev,hv,cv,nd,mode,rad,thr,words,kernel,_,_⟩:=traced_selection b p.n d0 p.order spans left
  have frame:=selector_frame d0 p.order spans left ev hv
  obtain ⟨B',_,X',W',V'⟩:=read_after_selector frame spans
  have score:=intrinsic_score p.order b r nd (V ▸ inj) words
  let ret:=relocateState (guarded code).length f
  have out : NLAIndividualReferenceSelectorWeightRoot.Result r ret:=
    ⟨NLAIndividualReferenceSelectorWeightData.cache_pc_transfer kernel.cache ret.pc,kernel.decision⟩
  refine ⟨v,r,ret,execute_sequence _ _ _ _ _ _ _ eb hb ev,halted_sequence _ _ _ hv,cv,nd,mode.trans mm,rad.trans rr,thr.trans tt,out,?_,?_⟩
  · intro i
    change _=(‖basisProjector (physicalX p.n f) (physicalW p.n f) i‖/NLASpectralBounds.nearestGap (physicalValues p.n f) i)^2
    rw [X',W',V'];exact score i
  · intro zero
    have result:=correct_after_zero_count A (physicalB p.n last) (physicalX p.n last) (physicalW p.n last)
      (physicalValues p.n last) out nd (thr.trans (tt.trans threshold)) near cap wx xw diag inj
      (by intros i;simpa only [X,W,V] using score i) zero
    change CorrectOutput A p.delta _ (referenceOutput p.n A f)
    simpa only [referenceOutput,B',X',W',V',B,X,W,V] using result
end NLARootIndividualReference
end
