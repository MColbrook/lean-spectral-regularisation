module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetGroupIntegrandWork
public import SpectralRegularisation.Implementation.RootBatchSelectedSourceImageWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport
def originalCompactAt (a:MachineState) (side:Bool) (j w:ℕ):ℕ:=a.indices (sourcePort side 177018)+2*(j*w)
theorem allocated_original_compact_words (a:MachineState) (side:Bool) (j w:ℕ)
    (width:a.indices (sourcePort side 177016)=w) (low:originalCompactAt a side j w+2*w≤a.indices 177011)
    (safe:a.indices 177011≤a.indices 177027):
    let alloc:=allocatedTarget (originalScene a side j)
    alloc.indices 143000=w ∧
    ∀ k<w,compactValue alloc side k=NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side j w) k:=by
  intro alloc
  let input:=atSelectedOrdinal a j
  let sc:=originalScene a side j
  have wh:input.indices (sourcePort side 177016)=w:=(ordinal_port a j _ (by cases side <;> decide)).trans width
  have ph:input.indices (sourcePort side 177018)=a.indices (sourcePort side 177018):=ordinal_port a j _ (by cases side <;> decide)
  have first:input.indices 177011=a.indices 177011:=ordinal_port a j _ (by decide)
  have top:input.indices 177027=a.indices 177027:=ordinal_port a j _ (by decide)
  obtain ⟨_,fr,_,_,_,sw,sp,idx,_,outside⟩:=selected_scene_ports input side
  have size:sc.indices 143000=w:=sw.trans wh
  have ord:sc.indices 143010=j:=idx.trans (by simp [input,atSelectedOrdinal])
  have ptr:sc.indices (selectedPanel side)=a.indices (sourcePort side 177018):=sp.trans ph
  have aw:alloc.indices 143000=w:=(allocated_target_layout sc).2.2.2.2.2.2.trans size
  obtain ⟨_,_,ai,ap⟩:=allocated_group_ports sc
  have addr:compactRowBase alloc side=originalCompactAt a side j w:=by
    unfold compactRowBase originalCompactAt; rw [(ap side).trans ptr,ai.trans ord,aw]
  refine ⟨aw,?_⟩;intro k hk;unfold compactValue;rw [addr]
  apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ (a.indices 177011) _ _ _ (by omega)
  intro x hx
  have room:x<sc.indices 31:=by change x<(selectedSceneInput input side).indices 31;rw [fr,top];exact hx.trans_le safe
  exact (allocated_target_prefix sc x room).trans (outside x (Or.inl (first.symm ▸ hx)))
end NLARootBatch.Packed
end
