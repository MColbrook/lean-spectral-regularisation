module

public import SpectralRegularisation.Implementation.RootBatchReferenceNormalizedSourceRowWork
public import SpectralRegularisation.Implementation.RootBatchAllocatedTargetCompactValuesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.Gather NLANodewiseQuotient

/-- All field pointers and source-indexed target data after selecting
the requested ordinal and allocating its private zero accumulator. -/
theorem original_target_scene_layout {n m w:ℕ} (a:MachineState) (side:Bool) (j:Fin m)
    (dim:a.indices 177003=n) (width:a.indices (sourcePort side 177016)=w)
    (compact:originalCompactAt a side j.val w+2*w≤a.indices 177011)
    (safe:a.indices 177011+2≤a.indices 177027) (room:panelOffset (a.indices (directionPanel side)) n m≤a.indices 177027)
    (z:ℂ) (value:complexWord a.memory (a.indices 177010+2*j.val)=z) :
    let s:=originalScene a side j.val
    let c:=allocatedTarget s
    s.indices 0=n ∧ s.indices 31=a.indices 177027 ∧ s.indices 133002=a.indices (sourcePort side 177014) ∧
    c.indices 133001=a.indices (sourcePort side 177012) ∧ c.indices 143000=w ∧ c.indices 132750=a.indices 177011 ∧
    complexWord c.memory (c.indices 132750)=orientedPole side z ∧
    compactRowBase c side=originalCompactAt a side j.val w ∧
    (∀ k<w,compactValue c side k=NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side j.val w) k) ∧
    (∀ t,t<a.indices 177011 → s.memory t=a.memory t) ∧
    directionSlot c side+2*n≤s.indices 31 :=by
  intro s c
  let input:=atSelectedOrdinal a j.val
  obtain ⟨n0,front,target,dir,ct,sw,sp,idx,node,old⟩:=selected_scene_ports input side
  have op (k:ℕ)(h:k≠143010):input.indices k=a.indices k:=ordinal_port a j.val k h
  have ord0:input.indices 143010=j.val:=by simp [input,atSelectedOrdinal]
  have top:s.indices 31=a.indices 177027:=front.trans (op _ (by decide))
  have sptr:s.indices 132750=a.indices 177011:=target.trans (op _ (by decide))
  have wh:s.indices 143000=w:=sw.trans ((op _ (by cases side <;> decide)).trans width)
  have cp:=allocated_group_ports s
  have nodePtr:c.indices 132750=a.indices 177011:=cp.2.1.trans sptr
  have ac:=allocated_original_compact_words a side j.val w width compact (by omega)
  have cw:c.indices 143000=w:=ac.1
  have dptr:c.indices 133001=a.indices (sourcePort side 177012):=cp.1.trans (dir.trans (op _ (by cases side <;> decide)))
  have word:complexWord s.memory (s.indices 132750)=orientedPole side z:=by
    change complexWord (selectedSceneInput input side).memory ((selectedSceneInput input side).indices 132750)=_
    rw [node];simp only [orientedPole,ord0,op 177010 (by decide),show input.memory=a.memory from rfl,value]
  have aword:complexWord c.memory (c.indices 132750)=orientedPole side z:=by
    rw [show c.indices 132750=s.indices 132750 from cp.2.1]
    apply Eq.trans _ word
    apply Complex.ext <;> apply allocated_target_prefix <;> omega
  have ch:compactRowBase c side=originalCompactAt a side j.val w:=by
    have ph:c.indices (selectedPanel side)=a.indices (sourcePort side 177018):=(cp.2.2.2 side).trans (sp.trans (op _ (by cases side <;> decide)))
    have oh:c.indices 143010=j.val:=cp.2.2.1.trans (idx.trans ord0)
    simp only [compactRowBase,originalCompactAt,ph,oh,cw]
  refine ⟨n0.trans ((op _ (by decide)).trans dim),top,ct.trans (op _ (by cases side <;> decide)),dptr,cw,nodePtr,aword,ch,ac.2,?_,?_⟩
  · intro t ht;exact old t (Or.inl ((op 177011 (by decide)).symm ▸ ht))
  · have addr:directionSlot c side=sourceRowSlot input side:=current_source_slot input side
    rw [addr,top];unfold sourceRowSlot
    rw [op (directionPanel side) (by cases side <;> decide),ord0,op 177003 (by decide),dim]
    have h:=Nat.mul_le_mul_right n j.isLt
    unfold panelOffset at room
    rw [Nat.succ_mul] at h;omega
end NLARootBatch.ReferenceTransport
end
