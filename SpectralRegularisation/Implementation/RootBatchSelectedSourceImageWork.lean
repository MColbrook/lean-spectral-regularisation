module

public import SpectralRegularisation.Implementation.RootBatchCompleteSelectedScanWork
public import SpectralRegularisation.Implementation.RootBatchGroupViewFromPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
def atSelectedOrdinal (a : MachineState) (j : ℕ):MachineState:={a with pc:=0,indices:=Function.update a.indices 143010 j}
def originalScene (a : MachineState) (left : Bool) (j : ℕ):=selectedSceneInput (atSelectedOrdinal a j) left

theorem ordinal_port (a : MachineState) (j k : ℕ) (h : k≠143010) : (atSelectedOrdinal a j).indices k=a.indices k:=by
  simp [atSelectedOrdinal,Function.update_of_ne h]
theorem inactive_scene_panel (a : MachineState) (left : Bool) :
    (selectedSceneInput a left).indices (selectedPanel (!left))=a.indices (selectedPanel (!left)):=by
  cases left <;> simp [selectedSceneInput,sceneWordResult,sceneArgs,sourcePort,selectedPanel,run,applyAssignment,destination,value]
theorem allocated_group_ports (a : MachineState) :
    (allocatedTarget a).indices 133001=a.indices 133001 ∧ (allocatedTarget a).indices 132750=a.indices 132750 ∧
    (allocatedTarget a).indices 143010=a.indices 143010 ∧ ∀ left,(allocatedTarget a).indices (selectedPanel left)=a.indices (selectedPanel left):=by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | solve | simp [allocatedTarget,zeroPrefixState,allocationInput,allocateSumArgs,run,applyAssignment,destination,value]
    | intro side;cases side <;> simp [allocatedTarget,zeroPrefixState,allocationInput,allocateSumArgs,run,applyAssignment,destination,value,selectedPanel]

/-- The current compact query is read from the preserved source prefix.
Previous direction rows can differ anywhere in their own output panel. -/
theorem selected_scene_prefix {a f : MachineState} {left : Bool} {N m j : ℕ}
    (fr : SelectedScanFrame a f left N j) (index : f.indices 143010=j) (lt : j<m)
    (queries : a.indices 177010+2*m≤a.indices 177011)
    (safe : a.indices 177011+2≤a.indices (directionPanel left))
    (room : panelOffset (a.indices (directionPanel left)) N m≤a.indices 177027) :
    ∀ x,x<a.indices 177011+2 → (selectedSceneInput f left).memory x=(originalScene a left j).memory x:=by
  let b:=atSelectedOrdinal a j
  have bn : b.indices 177011=a.indices 177011:=ordinal_port a j 177011 (by decide)
  have fn : f.indices 177011=a.indices 177011:=fr.metadata 177011 (by decide) (by decide)
  have fp : f.indices 177010=a.indices 177010:=fr.metadata 177010 (by decide) (by decide)
  have bp : b.indices 177010=a.indices 177010:=ordinal_port a j 177010 (by decide)
  have bj : b.indices 143010=j:=by simp [b,atSelectedOrdinal]
  have lo : a.indices (directionPanel left)≤a.indices 177027:=by unfold panelOffset at room;omega
  have early (x : ℕ) (hx : x<a.indices 177011) : f.memory x=b.memory x:=
    fr.words x (by omega) (Or.inl hx) (Or.inl (by omega))
  have point : complexWord f.memory (f.indices 177010+2*f.indices 143010)=complexWord b.memory (b.indices 177010+2*b.indices 143010):=by
    rw [fp,bp,index,bj];apply Complex.ext <;> apply early <;> omega
  obtain ⟨_,_,nodeF,_,_,_,_,_,vF,oldF⟩:=selected_scene_ports f left
  obtain ⟨_,_,nodeB,_,_,_,_,_,vB,oldB⟩:=selected_scene_ports b left
  rw [nodeF,fn,point] at vF
  rw [nodeB,bn] at vB
  have eq:=vF.trans vB.symm
  intro x hx;change (selectedSceneInput f left).memory x=(selectedSceneInput b left).memory x
  by_cases first : x=a.indices 177011
  · subst x;exact congrArg Complex.re eq
  by_cases second : x=a.indices 177011+1
  · subst x;exact congrArg Complex.im eq
  have prior : x<a.indices 177011:=by omega
  rw [oldF x (Or.inl (fn ▸ prior)),oldB x (Or.inl (bn ▸ prior))];exact early x prior
end NLARootBatch.Packed
end
