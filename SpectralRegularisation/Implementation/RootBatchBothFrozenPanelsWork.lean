module

public import SpectralRegularisation.Implementation.RootBatchSelectedOppositeSourceWork
public import SpectralRegularisation.Implementation.RootBatchResetSelectedSidesWork
public import SpectralRegularisation.Implementation.RootBatchSignsFromAccurateRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
def bothSelectedScans:=sequenceProgram (selectedRowScan true) (sequenceProgram (program selectedResetArgs) (selectedRowScan false))
theorem both_frozen_panels {N m:ℕ} (a : MachineState) (pc : a.pc=0) (L R : ℕ→PaperRow N)
    (n2 : 2≤N) (left : FrozenSelectedPanel a true L m) (right : FrozenSelectedPanel a false R m)
    (zero : a.indices 143010=0) (one : a.indices 176997=1)
    (source : a.indices (selectedPanel true)=a.indices (sourcePort true 177018))
    (ordered : panelOffset (a.indices (directionPanel true)) N m≤a.indices (directionPanel false)) :
    ∃ t f,execute bothSelectedScans t a=some f ∧ Halted bothSelectedScans f ∧
      t≤rowCostPrefix L (a.indices (sourcePort true 177016)) m+rowCostPrefix R (a.indices (sourcePort false 177016)) m+7 ∧
      (∀ i : Fin m,‖panelVector N f true i-(L i.val).ideal‖≤1/(10000*(N:ℝ)^4)) ∧
      (∀ i : Fin m,‖panelVector N f false i-(R i.val).ideal‖≤1/(10000*(N:ℝ)^4)) ∧
      (∀ k,selectedPersistent k=true → k≠143010 → f.indices k=a.indices k) ∧
      ∀ x,x<a.indices 177011 → f.memory x=a.memory x:=by
  obtain ⟨t,g,lex,lh,lc,_,lrows,lf⟩:=recover_all_selected_rows a pc true L n2 left zero one
  let c:={g with pc:=0}
  let b:=resetSelected c
  obtain ⟨prep,ph,bmem,bzero,src,resetMeta⟩:=selected_reset c rfl
  have lpre:=lf.before_node left.safe left.room
  have pre : SelectedSourcePrefix a b false:=by
    refine ⟨fun k hi ne=>(resetMeta k hi ne).trans (lf.metadata k hi ne),?_,fun x hx=>(congrFun bmem x).trans (lpre.early x hx)⟩
    change b.indices (selectedPanel true)=a.indices (selectedPanel true)
    exact (src true).trans ((lf.metadata _ (by decide) (by decide)).trans source.symm)
  have runits := (pre.metadata 176997 (by decide) (by decide)).trans one
  obtain ⟨u,f,rex,rh,rc,_,rrows,rf⟩:=scan_selected_panel b rfl false R n2 (right.next_inputs pre) bzero runits
  have v (k : ℕ) (hk : selectedPersistent k=true) (ne : k≠143010) : f.indices k=a.indices k:=(rf.metadata k hk ne).trans (pre.metadata k hk ne)
  have dL:=v (directionPanel true) (by decide) (by decide)
  have dR:=v (directionPanel false) (by decide) (by decide)
  have bL:=pre.metadata (directionPanel true) (by decide) (by decide)
  have bR:=pre.metadata (directionPanel false) (by decide) (by decide)
  have cap:=pre.metadata 177027 (by decide) (by decide)
  have node:=pre.metadata 177011 (by decide) (by decide)
  have bwidth:=pre.metadata (sourcePort false 177016) (by decide) (by decide)
  rw [bwidth] at rc
  have combined:=execute_sequence _ _ _ _ _ _ _ prep ph rex
  have hh:=halted_sequence (program selectedResetArgs) (selectedRowScan false) _ rh
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ lex lh combined,halted_sequence _ _ _ hh,?_,?_,?_,v,?_⟩
  · change t+1+(3+1+u)≤_;omega
  · intro i;rw [panel_vector_slot]
    change ‖storedSelectedRow f (panelOffset (f.indices (directionPanel true)) N i.val) N-_‖≤_
    rw [dL]
    have equal : storedSelectedRow f (panelOffset (a.indices (directionPanel true)) N i.val) N=storedSelectedRow g (panelOffset (a.indices (directionPanel true)) N i.val) N:=by
      have sep:=panelOffset_separate (a.indices (directionPanel true)) N i.isLt
      have lo : a.indices (directionPanel true)≤panelOffset (a.indices (directionPanel true)) N i.val:=by unfold panelOffset;omega
      have s0:=left.safe;have room:=left.room
      have keep (x : ℕ) (lb:panelOffset (a.indices (directionPanel true)) N i.val≤x)
          (ub:x<panelOffset (a.indices (directionPanel true)) N i.val+2*N) : f.memory x=g.memory x:=
        (rf.words x (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans (congrFun bmem x)
      ext k
      change complexWord f.memory _=complexWord g.memory _
      apply Complex.ext <;> apply keep <;> omega
    rw [equal];exact lrows i.val i.isLt
  · intro i;rw [panel_vector_slot]
    change ‖storedSelectedRow f (panelOffset (f.indices (directionPanel false)) N i.val) N-_‖≤_
    rw [dR,←bR];exact rrows i.val i.isLt
  · intro x hx;have e:=right.next_inputs pre
    exact ((rf.before_node e.safe e.room).early x (node ▸ hx)).trans (pre.early x hx)
end NLARootBatch.Packed
end
