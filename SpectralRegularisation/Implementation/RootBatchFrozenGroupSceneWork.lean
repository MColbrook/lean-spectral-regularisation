module

public import SpectralRegularisation.Implementation.RootBatchGroupScanStepWork
public import SpectralRegularisation.Implementation.RootBatchGroupReadBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def groupAt (a : MachineState) (j : ℕ) : MachineState :=
  {a with pc:=0,indices:=Function.update a.indices 133000 j}

def storedScene (a : MachineState) (q : ℕ→ℕ) :=directoryView (selectedGroupState a) q

theorem directory_index_prior (a : MachineState) (q : ℕ→ℕ) (k : ℕ)
    (non : ¬∃ o,(o,k)∈groupNaturalFields) (nz : k≠132752) (no : k≠132758) :
    (directoryView a q).indices k=a.indices k :=by simp [directoryView,non,nz,no]

theorem natural_fields_agree (a c : MachineState) (q : ℕ→ℕ) (x : ℕ×ℕ) (member : x∈groupNaturalFields) :
    (directoryView a q).indices x.2=(directoryView c q).indices x.2 :=by
  classical
  have inList : ∃ o,(o,x.2)∈groupNaturalFields:=⟨x.1,by simpa using member⟩
  by_cases h : x.2=132752 <;> by_cases u : x.2=132758 <;> simp [directoryView,h,u,inList]

theorem frozen_group_scene {a s : MachineState} {N j : ℕ} (q : ℕ→ℕ) (fr : GroupLoopFrame a s N)
    (idx : s.indices 133000=j) (room : a.indices 132797+2*N≤a.indices 133011)
    (below : a.indices 133001+21*j+21≤a.indices 132797) :
    GroupWordFrame (storedScene (groupAt a j) q) (storedScene s q) (a.indices 132797) :=by
  let base:=groupAt a j
  let c:=selectedGroupState s
  let b:=selectedGroupState base
  have olds (x : ℕ) (hx : x<a.indices 132797) : s.memory x=a.memory x:=
    fr.words x (by omega) (Or.inl hx)
  obtain ⟨ca,ct,cm,_,cr,cp⟩:=selected_group_addresses s
  obtain ⟨ba,bt,bm,_,br,bp⟩:=selected_group_addresses base
  have proper (k : ℕ) (h : k≠133000) : base.indices k=a.indices k:=by simp [base,groupAt,Function.update_of_ne h]
  have slot : c.indices 133005=a.indices 133001+21*j:=by rw [ca,idx,fr.large 133001 (by decide) (by decide) (by decide)]
  have bslot : b.indices 133005=a.indices 133001+21*j:=by rw [ba,proper 133001 (by decide)];simp [base,groupAt]
  have mem (x : ℕ) (hx : x<a.indices 132797) : c.memory x=b.memory x:=(congrFun cm x).trans ((olds x hx).trans (congrFun bm x).symm)
  have index (k : ℕ) (non : ¬∃ o,(o,k)∈groupNaturalFields) (nz : k≠132752) (no : k≠132758)
      (keep : c.indices k=b.indices k) :
      (directoryView c q).indices k=(directoryView b q).indices k:=by
    rw [directory_index_prior _ _ _ non nz no,directory_index_prior _ _ _ non nz no,keep]
  have main (k : ℕ) (big : 133000<k) (ne : k≠133005) : (directoryView c q).indices k=(directoryView b q).indices k:=by
    apply index _ (by simp [groupNaturalFields];omega) (by omega) (by omega)
    exact (cr k (by omega) ne).trans ((fr.large k (by omega) (by omega) ne).trans ((br k (by omega) ne).trans (proper k (by omega))).symm)
  have low (k : ℕ) (above : 132700≤k) (ne : k≠133005) (lo : k≠133000)
      (same : s.indices k=a.indices k) (non : ¬∃ o,(o,k)∈groupNaturalFields) (nz : k≠132752) (no : k≠132758) :
      (directoryView c q).indices k=(directoryView b q).indices k:=by
    apply index _ non nz no
    exact (cr k above ne).trans (same.trans ((br k above ne).trans (proper k lo)).symm)
  have pan (side : Bool) : (directoryView c q).indices (selectedPanel side)=(directoryView b q).indices (selectedPanel side):=by
    apply index _ (by cases side <;> simp [selectedPanel,groupNaturalFields]) (by cases side <;> decide) (by cases side <;> decide)
    exact (cp side).trans ((fr.panel side).trans ((bp side).trans (proper _ (by cases side <;> decide))).symm)
  refine ⟨mem,?_,fun x m=>natural_fields_agree b c q x m |>.symm,?_,main 143000 (by decide) (by decide),?_,?_,?_⟩
  · apply index _ (by simp [groupNaturalFields]) (by decide) (by decide)
    exact ct.trans ((fr.large 133011 (by decide) (by decide) (by decide)).trans (bt.trans (proper 133011 (by decide))).symm)
  · intro x hx
    have has : ∃ k,(k,x.2)∈groupRealFields:=⟨x.1,by simpa using hx⟩
    have bound : ∀ y∈groupRealFields,y.1<21:=by decide +kernel
    have le:=bound (Classical.choose has,x.2) (Classical.choose_spec has)
    change (directoryView c q).registers x.2=(directoryView b q).registers x.2
    simp only [directoryView,dif_pos has];rw [slot,bslot];apply mem;change Classical.choose has<21 at le;omega
  · intro side;change compactRowBase (directoryView c q) side=compactRowBase (directoryView b q) side
    unfold compactRowBase;rw [pan,main 143010 (by decide) (by decide),main 143000 (by decide) (by decide)]
  · exact low _ (by decide) (by decide) (by decide) fr.node (by simp [groupNaturalFields]) (by decide) (by decide)
  · exact low _ (by decide) (by decide) (by decide) fr.sum (by simp [groupNaturalFields]) (by decide) (by decide)
end NLARootBatch.Packed
end
