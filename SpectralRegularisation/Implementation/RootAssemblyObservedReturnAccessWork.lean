module

public import SpectralRegularisation.Implementation.RootAssemblyObservedPrivateReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyParentReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyGridCarriedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
open scoped Matrix.Norms.L2Operator

/-- The addressed parent view after an ordinary private call retains the old
spectrum, the cutoff, both old basis pointers and the three triangularization
matrices, alongside its child output. -/
theorem return_frame_from_words {n m len:ℕ} {sel f parent packed:MachineState}
    (cm:m+sel.indices 114013=n) (place:OrderedPlacement n parent packed) (r:Receiver n m parent packed)
    (ptr:f.indices (bank 0 150100)=packed.indices 31)
    (front:f.indices (bank 0 31)=packed.indices 31+words (n-m))
    (memory:∀ i,i<packed.indices 31 → f.memory (len+4*i)=packed.memory i)
    (indices:∀ i,i≠31 → i≠150100 → f.indices (bank 0 i)=packed.indices i)
    (reals:∀ i,f.registers (bank 0 i)=packed.registers i)
    (snap:Snapshot n sel packed) (x:packed.indices 120002=sel.indices 120002) (w:packed.indices 120003=sel.indices 120003):
    Access n m parent (viewpoint len f) ∧ Carried n sel (viewpoint len f) ∧
    (viewpoint len f).indices 120002=sel.indices 120002 ∧ (viewpoint len f).indices 120003=sel.indices 120003 :=by
  let view:=viewpoint len f
  let d:=n-m
  have idx (j:ℕ) (h31:j≠31) (h150:j≠150100):view.indices j=packed.indices j:=indices j h31 h150
  have rr (j:ℕ):view.registers j=packed.registers j:=reals j
  have pointer:view.indices 150100=packed.indices 31:=ptr
  have frontier:view.indices 31=packed.indices 31+words d:=front
  have low (j:ℕ) (hj:j<packed.indices 31):view.memory j=packed.memory j:=memory j hj
  refine ⟨?_,?_,(idx 120002 (by decide) (by decide)).trans x,(idx 120003 (by decide) (by decide)).trans w⟩
  · have pack:=r.frontier
    unfold NLARootAssemblyChildCrop.packet at pack
    have pmem:parent.indices 31≤packed.indices 31:=by omega
    have mat (i:ℕ) (src:i=91063 ∨ i=91064 ∨ i=91065): view.indices i=parent.indices i :=
      (idx i (by rcases src with rfl|rfl|rfl <;> decide) (by rcases src with rfl|rfl|rfl <;> decide)).trans (place.addresses i src)
    refine ⟨(idx 150082 (by decide) (by decide)).trans snap.saved,
      (idx 114013 (by decide) (by decide)).trans (snap.bad.trans (by omega)),mat,place.spans,?_,?_,?_,?_⟩
    · rw [frontier];omega
    · intro j hj
      exact (low j (hj.trans_le pmem)).trans (r.frame j (Or.inl (by unfold NLARootAssemblyChildCrop.packet;omega)))
    · change NLARootAssemblyShiftWrite.startWord n (n-m) (view.indices 91065)+2*n*(n-m)≤view.indices 150100
      rw [mat 91065 (Or.inr (Or.inr rfl)),pointer]
      have fits:=place.spans 91065 (Or.inr (Or.inr rfl))
      have hm:m≤n:=by omega
      have split:m+(n-m)=n:=by omega
      have addr:NLARootAssemblyShiftWrite.startWord n (n-m) (parent.indices 91065)+2*n*(n-m)=
          parent.indices 91065+2*(n*n)+2*m:=by
        unfold NLARootAssemblyShiftWrite.startWord
        rw [show n-(n-m)=m by omega]
        nlinarith only [congrArg (fun x:ℕ=>2*n*x) split]
      rw [addr];omega
    · rw [pointer,frontier]

  · have bad : view.indices 114013=sel.indices 114013:=(idx 114013 (by decide) (by decide)).trans snap.bad
    have order : d=sel.indices 114013:=by dsimp [d];omega
    refine ⟨(idx 150082 (by decide) (by decide)).trans snap.saved,bad,
      (idx 120004 (by decide) (by decide)).trans snap.nodes,(idx 114011 (by decide) (by decide)).trans snap.scores,
      (rr 114001).trans snap.cutoff,(rr 90000).trans snap.tolerance,snap.frontier.trans (frontier ▸ Nat.le_add_right _ _),?_,?_⟩
    · intro j hj;exact (low j (hj.trans_le snap.frontier)).trans (snap.protectedMemory j hj)
    · change view.indices 150100+2*(view.indices 114013*view.indices 114013)+2*view.indices 114013≤view.indices 31
      rw [pointer,frontier,bad,←order]
      unfold words;omega
end NLARootIndividualReference
end
