module

public import SpectralRegularisation.Implementation.RootBatchFrozenGroupSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

structure GroupEntryPrefix (a s : MachineState) (B : ℕ) : Prop where
  words : ∀ x,x<B → s.memory x=a.memory x
  directory : s.indices 133001=a.indices 133001
  scratch : s.indices 133011=a.indices 133011
  width : s.indices 143000=a.indices 143000
  ordinal : s.indices 143010=a.indices 143010
  sum : s.indices 132797=a.indices 132797
  node : s.indices 132750=a.indices 132750
  panel : ∀ side,s.indices (selectedPanel side)=a.indices (selectedPanel side)

theorem frozen_group_from_prefix {a s : MachineState} {B j : ℕ} (q : ℕ→ℕ) (fr : GroupEntryPrefix a s B)
    (idx : s.indices 133000=j) (below : a.indices 133001+21*j+21≤B) :
    GroupWordFrame (storedScene (groupAt a j) q) (storedScene s q) B :=by
  let base:=groupAt a j
  let c:=selectedGroupState s
  let b:=selectedGroupState base
  have olds:=fr.words
  obtain ⟨ca,ct,cm,_,cr,cp⟩:=selected_group_addresses s
  obtain ⟨ba,bt,bm,_,br,bp⟩:=selected_group_addresses base
  have proper (k : ℕ) (h : k≠133000) : base.indices k=a.indices k:=by simp [base,groupAt,Function.update_of_ne h]
  have slot : c.indices 133005=a.indices 133001+21*j:=by rw [ca,idx,fr.directory]
  have bslot : b.indices 133005=a.indices 133001+21*j:=by rw [ba,proper 133001 (by decide)];simp [base,groupAt]
  have mem (x : ℕ) (hx : x<B) : c.memory x=b.memory x:=(congrFun cm x).trans ((olds x hx).trans (congrFun bm x).symm)
  have index (k : ℕ) (non : ¬∃ o,(o,k)∈groupNaturalFields) (nz : k≠132752) (no : k≠132758)
      (keep : c.indices k=b.indices k) :
      (directoryView c q).indices k=(directoryView b q).indices k:=by
    rw [directory_index_prior _ _ _ non nz no,directory_index_prior _ _ _ non nz no,keep]
  have main (k : ℕ) (big : 133000<k) (ne : k≠133005) (same : s.indices k=a.indices k) : (directoryView c q).indices k=(directoryView b q).indices k:=by
    apply index _ (by simp [groupNaturalFields];omega) (by omega) (by omega)
    exact (cr k (by omega) ne).trans ((same).trans ((br k (by omega) ne).trans (proper k (by omega))).symm)
  have low (k : ℕ) (above : 132700≤k) (ne : k≠133005) (lo : k≠133000)
      (same : s.indices k=a.indices k) (non : ¬∃ o,(o,k)∈groupNaturalFields) (nz : k≠132752) (no : k≠132758) :
      (directoryView c q).indices k=(directoryView b q).indices k:=by
    apply index _ non nz no
    exact (cr k above ne).trans (same.trans ((br k above ne).trans (proper k lo)).symm)
  have pan (side : Bool) : (directoryView c q).indices (selectedPanel side)=(directoryView b q).indices (selectedPanel side):=by
    apply index _ (by cases side <;> simp [selectedPanel,groupNaturalFields]) (by cases side <;> decide) (by cases side <;> decide)
    exact (cp side).trans ((fr.panel side).trans ((bp side).trans (proper _ (by cases side <;> decide))).symm)
  refine ⟨mem,?_,fun x m=>natural_fields_agree b c q x m |>.symm,?_,main 143000 (by decide) (by decide) fr.width,?_,?_,?_⟩
  · apply index _ (by simp [groupNaturalFields]) (by decide) (by decide)
    exact ct.trans ((fr.scratch).trans (bt.trans (proper 133011 (by decide))).symm)
  · intro x hx
    have has : ∃ k,(k,x.2)∈groupRealFields:=⟨x.1,by simpa using hx⟩
    have bound : ∀ y∈groupRealFields,y.1<21:=by decide +kernel
    have le:=bound (Classical.choose has,x.2) (Classical.choose_spec has)
    change (directoryView c q).registers x.2=(directoryView b q).registers x.2
    simp only [directoryView,dif_pos has];rw [slot,bslot];apply mem;change Classical.choose has<21 at le;omega
  · intro side;change compactRowBase (directoryView c q) side=compactRowBase (directoryView b q) side
    unfold compactRowBase;rw [pan,main 143010 (by decide) (by decide) fr.ordinal,main 143000 (by decide) (by decide) fr.width]
  · exact low _ (by decide) (by decide) (by decide) fr.node (by simp [groupNaturalFields]) (by decide) (by decide)
  · exact low _ (by decide) (by decide) (by decide) fr.sum (by simp [groupNaturalFields]) (by decide) (by decide)
end NLARootBatch.Packed
end

