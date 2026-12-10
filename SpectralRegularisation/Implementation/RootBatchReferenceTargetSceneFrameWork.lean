module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedTargetDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLANodewiseQuotient
/-- Selecting a group changes the descriptor address and scratch frontier.
The target compact coefficient row, target node and sum keep their addresses. -/
theorem target_scene_frame (a : MachineState) (left : Bool) (j : ℕ) (q : ℕ→ℕ) :
    let input:=selectedGroupState (groupAt a j)
    let f:=storedScene (groupAt a j) q
    input.indices 133005=a.indices 133001+21*j ∧ input.indices 31=a.indices 133011 ∧
    input.memory=a.memory ∧ f.memory=a.memory ∧ f.indices 31=a.indices 133011 ∧
    f.indices 143000=a.indices 143000 ∧ f.indices 132750=a.indices 132750 ∧
    f.indices 132797=a.indices 132797 ∧ compactRowBase f left=compactRowBase a left ∧
    ∀ t,compactValue f left t=compactValue a left t :=by
  intro input f
  obtain ⟨slot,front,mem,_,keeps,pan⟩:=selected_group_addresses (groupAt a j)
  have baseEq (k : ℕ) (hk : k≠133000) : (groupAt a j).indices k=a.indices k:=by simp [groupAt,hk]
  have addr : input.indices 133005=a.indices 133001+21*j:=by
    rw [baseEq 133001 (by decide),show (groupAt a j).indices 133000=j by simp [groupAt]] at slot
    exact slot
  have top : input.indices 31=a.indices 133011:=front.trans (baseEq _ (by decide))
  have fm : f.memory=a.memory:=mem
  have idx (k : ℕ) (he : ¬∃ o,(o,k)∈groupNaturalFields) (hk : 132700≤k)
      (a1:k≠132752) (a2:k≠132758) (a3:k≠133005) (a4:k≠133000): f.indices k=a.indices k:=by
    exact (directory_index_prior input q k he a1 a2).trans ((keeps k hk a3).trans (baseEq k a4))
  have ft:f.indices 31=a.indices 133011:=(directory_index_prior input q 31 (by simp [groupNaturalFields]) (by decide) (by decide)).trans top
  have width:f.indices 143000=a.indices 143000:=idx _ (by simp [groupNaturalFields]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have panel : f.indices (selectedPanel left)=a.indices (selectedPanel left):=by
    apply (directory_index_prior input q _ (by cases left <;> simp [selectedPanel,groupNaturalFields]) (by cases left <;> decide) (by cases left <;> decide)).trans
    exact (pan left).trans (baseEq _ (by cases left <;> decide))
  have row:f.indices 143010=a.indices 143010:=idx _ (by simp [groupNaturalFields]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c:compactRowBase f left=compactRowBase a left:=by simp only [compactRowBase,panel,row,width]
  refine ⟨addr,top,mem,fm,ft,width,idx _ (by simp [groupNaturalFields]) (by decide) (by decide) (by decide) (by decide) (by decide),
    idx _ (by simp [groupNaturalFields]) (by decide) (by decide) (by decide) (by decide) (by decide),c,?_⟩
  intro t;simp only [compactValue,fm,c]
end NLARootBatch.ReferenceTransport
end
