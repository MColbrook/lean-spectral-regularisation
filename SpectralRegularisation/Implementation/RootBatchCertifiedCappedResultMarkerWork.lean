module

public import SpectralRegularisation.Implementation.RootBatchCorrectMeasuredCappedCountWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Correction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.MixedReference
open scoped Matrix.Norms.L2Operator
structure CappedResult {p:Parameters}(A B E:CMatrix p.n)(u:ℝ)(s:MachineState):Prop where
  frozen:FrozenPayload p A s
  proxy:physicalE p.n s=E
  change:Real.sqrt (frobeniusSquared (physicalB p.n s-B))≤u
  retention:(9/10:ℝ)*‖B.charpoly.discr‖≤‖(physicalB p.n s).charpoly.discr‖
theorem preserve_frozen_pc {p:Parameters}{A:CMatrix p.n}{s:MachineState}(packet:FrozenPayload p A s)(pc:ℕ):
    FrozenPayload p A {s with pc:=pc}:=by
  obtain ⟨⟨score,flags,I,positive,valid,cap⟩,tol,spans⟩:=packet
  exact ⟨⟨score,flags,⟨I.dimension,I.span,I.close,I.inverse,I.diagonalization,I.injective,I.threshold,I.scores,I.count,I.cap⟩,positive,valid,cap⟩,tol,spans⟩
theorem CappedResult.reloc {p:Parameters}{A B E:CMatrix p.n}{u:ℝ}{s:MachineState}(h:CappedResult A B E u s)(off:ℕ):
    CappedResult A B E u (relocateState off s):=⟨preserve_frozen_pc h.frozen _,h.proxy,h.change,h.retention⟩
theorem publish_capped_result {p:Parameters}{A B E:CMatrix p.n}{u:ℝ}{s:MachineState}(h:CappedResult A B E u s):
    ∃ f,execute markFrozen 1 {s with pc:=0}=some f ∧ Halted markFrozen f ∧ f.indices 114016=3 ∧ CappedResult A B E u f:=by
  let a:MachineState:={s with pc:=0}
  obtain ⟨ex,hf,tag⟩:=mark_frozen a rfl
  have sameB:physicalB p.n (markedFrozen a)=physicalB p.n s:=by
    change NLAFFTClientCauchyDenseCanonicalData.rawMatrix s.memory ((Function.update s.indices 114016 3) 120001) p.n p.n=_
    rw [Function.update_of_ne (by decide : (120001:ℕ)≠114016)];rfl
  have sameE:physicalE p.n (markedFrozen a)=physicalE p.n s:=by
    change NLAFFTClientCauchyDenseCanonicalData.rawMatrix s.memory ((Function.update s.indices 114016 3) 118000) p.n p.n=_
    rw [Function.update_of_ne (by decide : (118000:ℕ)≠114016)];rfl
  exact ⟨_,ex,hf,tag,(preserve_frozen_pc h.frozen 0).mark,sameE.trans h.proxy,sameB.symm ▸ h.change,sameB.symm ▸ h.retention⟩
theorem suffix_capped_result {p:Parameters}{A B E:CMatrix p.n}{u:ℝ}{body:Program}{s a:MachineState}{t:ℕ}
    (ex:execute body t s=some a)(halt:Halted body a)(h:CappedResult A B E u a):
    ∃ f,execute (sequenceProgram body markFrozen) (t+1+1) s=some f ∧ Halted (sequenceProgram body markFrozen) f ∧ f.indices 114016=3 ∧ CappedResult A B E u f:=by
  obtain ⟨f,ef,hf,tag,packet⟩:=publish_capped_result h
  exact ⟨_,execute_sequence body markFrozen s a f t 1 ex halt ef,halted_sequence body markFrozen f hf,tag,packet.reloc _⟩
end NLARootBatch.Log.Correction
end
