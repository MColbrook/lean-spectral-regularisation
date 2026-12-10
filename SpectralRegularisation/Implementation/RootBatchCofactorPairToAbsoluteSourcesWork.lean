module

public import SpectralRegularisation.Implementation.RootBatchCaptureCofactorPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather
  NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData NLANaturalIndexCode
theorem actual_cofactor_sources {n r s lambda Q F S z X W B ticks:ℕ} (D:SourceData n r s) (a raw:MachineState)
    (stored:Stored D lambda Q F S X W a) (live:Live n r s lambda Q F S z X W B)
    (stage:NLAFFTClientResolventCofactorPairRoot.Output 32 n r s lambda Q F S z n B ticks a raw)
    (lp:a.indices 120004=lambda) (qp:a.indices 181212=Q) (zp:a.indices 113707=z):
    ∃ (pick:Selected D (vectorWords n a.memory z)) (f:MachineState),execute (program captureArgs) 12 {raw with pc:=0}=some f ∧
      Halted (program captureArgs) f ∧ OriginalCauchyArrays D (vectorWords n a.memory z) f ∧
      AbsoluteAdjugateSources D (vectorWords n a.memory z) pick f ∧ f.memory=raw.memory ∧
      f.indices 31=finalEnd 32 n r s n S B ∧ (∀ x,x<B → f.memory x=a.memory x):=by
  obtain ⟨hw,hz,_,_⟩:=source_views D stored live stage
  have picked:=pair_selection D hw stage
  rw [hz] at picked
  obtain ⟨pick,right,left⟩:=picked
  obtain ⟨f,go,halt,mem,regs,reads,keep⟩:=capture_cofactor_registers {raw with pc:=0} rfl
  have top:f.indices 31=finalEnd 32 n r s n S B:=reads.frontier.trans stage.returned.fullEnd
  have bend:=base_le_adjointEnd n s S B
  have ar:=adjointEnd_le_rightEnd 32 n r s n S B
  have endAt:=rightEnd_le_finalEnd 32 n r s n S B
  have lptr:f.indices 187170=lambda:=reads.poles.trans ((stage.indices _ (by decide)).trans lp)
  have qptr:f.indices 187171=Q:=reads.q.trans ((stage.indices _ (by decide)).trans qp)
  have sptr:f.indices 187172=B:=reads.sh.trans stage.returned.adjointBase
  have zptr:f.indices 113707=z:=reads.queries.trans ((stage.indices _ (by decide)).trans zp)
  have rp:f.indices 113711=rightBase 32 n r s n S B:=reads.right.trans stage.returned.rightBase
  have ap:f.indices 113712=leftBase 32 n r s n S B:=reads.left.trans stage.returned.leftBase
  change f.memory=raw.memory at mem
  refine ⟨pick,f,go,halt,⟨reads.n.trans stage.returned.order,reads.r.trans stage.returned.rightSize,
    reads.s.trans stage.returned.leftSize,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨reads.widthR.trans stage.returned.rightSize,reads.widthL.trans stage.returned.leftSize,?_,?_,?_,?_⟩,mem,top,?_⟩
  · rw [lptr,top];exact live.nodes.trans (bend.trans (ar.trans endAt))
  · rw [qptr,top,←Nat.mul_assoc];exact live.q.trans (bend.trans (ar.trans endAt))
  · rw [sptr,top];have e:=adjoint_output_end n s S B
    rw [Nat.mul_comm s n,←Nat.mul_assoc];exact e.trans (ar.trans endAt)
  · rw [zptr,top];exact live.query.trans (bend.trans (ar.trans endAt))
  · intro i;rw [mem,lptr];exact eigenvalue_word D _ _ _ _ _ hw i
  · intro i j;rw [mem,qptr];exact Q_word D _ _ _ _ _ hw i j
  · intro i j;rw [mem,sptr];exact SH_word D _ _ _ _ _ hw i j
  · intro i;rw [mem,zptr];exact congrFun hz i
  · rw [rp,top,←Nat.mul_assoc,NLAFFTClientResolventCofactorPairWordFrames.right_payload_end];exact endAt
  · rw [ap,top,←Nat.mul_assoc];exact NLAFFTClientResolventCofactorPairWordFrames.left_payload_before_end 32 n r s n S B
  · rw [mem,rp];exact right
  · rw [mem,ap];exact left
  · intro x hx;rw [mem];exact stage.memory x (Or.inl hx)
end NLARootBatch.Pairing
end
