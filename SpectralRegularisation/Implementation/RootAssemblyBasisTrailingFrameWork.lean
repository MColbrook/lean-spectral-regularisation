module


public import SpectralRegularisation.Implementation.RootAssemblyParentProductInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyParentWriteAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyTrailingWriteFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentReturnedErrorWork
public import SpectralRegularisation.Implementation.RootAssemblyTrailingMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open NLARootAssemblyPrivateDescent Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
 NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild NLARootAssemblyShiftWrite
open scoped Matrix.Norms.L2Operator

structure NeededTransport (base:ℕ) (f finish:MachineState):Prop where
  offset:finish.indices 0=base
  stride:finish.indices 2=4
  indices:∀ j,needed j → j≠150110 → (viewpoint base finish).indices j=(viewpoint base f).indices j
  memory:∀ j,j<(viewpoint base f).indices 31 → (viewpoint base finish).memory j=(viewpoint base f).memory j

theorem write_products_needed_frame (n m base:ℕ) (hm:m≤n) (parent old shifted:MachineState)
    (order:parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065)
    (access:Access n m parent (viewpoint base old)) (tr:NeededTransport base old shifted) :
    ∃ t f,execute (instructions 0 0 writeTrailing) (3*t) {shifted with pc:=0}=some f ∧
      Halted (instructions 0 0 writeTrailing) f ∧ t≤18*(n-m)*(n-m)+15*(n-m)+35 ∧ MatrixInputs n base parent f ∧
      (∀ j,(viewpoint base old).indices 150100≤j → (viewpoint base f).memory j=(viewpoint base shifted).memory j) ∧
      (viewpoint base f).indices 150100=(viewpoint base old).indices 150100 ∧ (viewpoint base f).indices 114013=n-m ∧ WrittenBlock n m base parent old shifted f := by
  let v:=viewpoint base old
  let s:=viewpoint base shifted
  let d:=n-m
  have n':s.indices 150082=n:=(tr.indices _ (by first | exact of_decide_eq_true rfl | simp [needed]) (by first | exact of_decide_eq_true rfl | simp [needed])).trans access.dimension
  have d':s.indices 114013=d:=(tr.indices _ (by first | exact of_decide_eq_true rfl | simp [needed]) (by first | exact of_decide_eq_true rfl | simp [needed])).trans access.childOrder
  have baseOld:v.indices 91065=parent.indices 91065:=access.matrices _ (Or.inr (Or.inr rfl))
  have baseNew:s.indices 91065=v.indices 91065:=tr.indices _ (by first | exact of_decide_eq_true rfl | simp [needed]) (by first | exact of_decide_eq_true rfl | simp [needed])
  have oldPtr:s.indices 150100=v.indices 150100:=tr.indices _ (by first | exact of_decide_eq_true rfl | simp [needed]) (by first | exact of_decide_eq_true rfl | simp [needed])
  have sep:startWord n d (s.indices 91065)+2*n*d≤s.indices 150100:=by rw [baseNew,oldPtr];exact access.separation
  have oldT:readMatrix s.memory (s.indices 91065) n=readMatrix parent.memory (parent.indices 91065) n:=by
    rw [baseNew,baseOld]
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (parent.indices 31)
    · exact access.spans _ (Or.inr (Or.inr rfl))
    · intro j hj
      exact (tr.memory j (hj.trans_le access.parentBelow)).trans (access.original j hj)
  have oldE:readMatrix s.memory (s.indices 150100) d=(response 0 base d old).perturbation:=by
    rw [oldPtr,←packet_error]
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq d _ (v.indices 31)
    · have h:=access.returned
      change v.indices 150100+words d≤v.indices 31 at h
      unfold words at h;omega
    · exact tr.memory
  obtain ⟨t,out,ex,hf,ct,upper,lower⟩:=write_matrix s n m hm n' d' sep
  obtain ⟨f,ef,halt,sim,_⟩:=run_private 0 base writeTrailing s {shifted with pc:=0} out t
    (viewpoint_sim base shifted tr.offset tr.stride) ex hf
  have mem:(viewpoint base f).memory=out.memory:=by
    funext j
    change f.memory (base+4*j)=_
    simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have ptr:s.indices 91065=parent.indices 91065:=baseNew.trans baseOld
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  obtain ⟨keep,outside⟩:=writer_frame s out t n d n' d' (Nat.sub_le n m) sep ex hf
  have high (i:ℕ) (hi:needed i) : (viewpoint base f).indices i=s.indices i:=(sim.idx i).trans (keep i hi)
  have oldIx (i:ℕ) (hi:i=91063 ∨ i=91064 ∨ i=91065):s.indices i=parent.indices i:=
    (tr.indices i (by rcases hi with rfl|rfl|rfl <;> first | decide | simp [needed]) (by rcases hi with rfl|rfl|rfl <;> first | decide | simp [needed])).trans (access.matrices i hi)
  have ineq (i:ℕ) (hi:i=91063 ∨ i=91064 ∨ i=91065):needed i:=by
    rcases hi with rfl|rfl|rfl <;> simp [needed]
  have span:s.indices 91065+2*(n*n)≤s.indices 150100:=by
    have split:m+d=n:=by dsimp [d];omega
    have addr:startWord n d (s.indices 91065)+2*n*d = s.indices 91065+2*(n*n)+2*m:=by
      unfold startWord
      rw [show n-d=m by omega]
      nlinarith only [congrArg (fun x:ℕ=>2*n*x) split]
    omega
  have pre (i:ℕ) (hi:i=91063 ∨ i=91064):parent.indices i+2*(n*n)≤parent.indices 91065:=by rcases hi with rfl|rfl <;> omega
  have ins:MatrixInputs n base parent f:=by
    refine ⟨?_,sim.stride,(high _ (by simp [needed])).trans n',?_,?_,?_⟩
    · simpa only [Fin.val_zero,Nat.add_zero] using sim.offset
    · intro i hi;exact (high _ (ineq i hi)).trans (oldIx i hi)
    · intro i hi
      rw [high _ (ineq i hi),high _ (by simp [needed])]
      rcases hi with rfl|rfl|rfl
      · rw [oldIx _ (Or.inl rfl)];rw [ptr] at span;omega
      · rw [oldIx _ (Or.inr (Or.inl rfl))];rw [ptr] at span;omega
      · exact span
    · intro i hi
      rw [mem]
      apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (parent.indices 91065) _ _ (pre i hi)
      intro j hj
      have fits:=access.spans 91065 (Or.inr (Or.inr rfl))
      have below:j<parent.indices 31:=by omega
      exact (outside j (Or.inl (ptr ▸ hj))).trans ((tr.memory j (below.trans_le access.parentBelow)).trans (access.original j below))
  refine ⟨t,f,ef,halt,ct,ins,?_,(high _ (by simp [needed])).trans oldPtr,(high _ (by simp [needed])).trans d',?_⟩
  · intro j hj
    rw [mem]
    exact outside j (Or.inr (span.trans (oldPtr ▸ hj)))
  unfold WrittenBlock
  rw [mem,←ptr]
  constructor
  · intro a b h
    have eq:=(upper a b h).trans (congrFun (congrFun oldT a) b)
    simpa only [ptr] using eq
  · change (readMatrix out.memory (s.indices 91065) n).submatrix (trailing n m) (trailing n m)=newBlock n m parent (response 0 base d old) z
    rw [lower,oldT,oldE]
    exact doubled_child parent (response 0 base d old) z

end NLARootAssemblyGridOrigin
end
