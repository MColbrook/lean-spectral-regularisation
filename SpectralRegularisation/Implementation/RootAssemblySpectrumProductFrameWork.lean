module


public import SpectralRegularisation.Implementation.RootAssemblyParentStoredProductWork
public import SpectralRegularisation.Implementation.RootAssemblyParentProductInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyConjugatedMatrixWork
public import SpectralRegularisation.Implementation.RootAssemblyParentRestoredMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena
 NLARootAssemblyPrivateReturn NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyShiftWrite

theorem store_inputs_frame {n m base:ℕ} (hm:m≤n) (A:CMatrix n) (sel parent old shifted written:MachineState)
    (data:ParentData n m sel parent) (wr:WrittenBlock n m base parent old shifted written)
    (ins:MatrixInputs n base parent written) :
    ∃ t f,execute (instructions 0 0 conjugate) (3*t) {written with pc:=0}=some f ∧ Halted (instructions 0 0 conjugate) f ∧
      t≤100*(n+1)^3+24 ∧
      (viewpoint base f).indices 150122=(viewpoint base written).indices 150100+words ((viewpoint base written).indices 114013)+2*(n*n) ∧
      (∀ j,(viewpoint base f).indices 150122+2*(n*n)≤j → (viewpoint base f).memory j=(viewpoint base written).memory j) ∧
      ∀ e:Fin m ↪ Fin n,let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
        storedParent n base f-A=(assembledOutput hm A sel parent e (response 0 base (n-m) old) z).perturbation := by
  let s:=viewpoint base written
  obtain ⟨t,out,ex,halt,ct,addr,mat,frame,_⟩:=conjugate_run s n ins.size ins.room
  obtain ⟨f,ef,hf,sim,_⟩:=run_private 0 base conjugate s {written with pc:=0} out t
    (viewpoint_sim base written ins.offset ins.stride) ex halt
  have mem:(viewpoint base f).memory=out.memory:=by
    funext j
    change f.memory (base+4*j)=_
    simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have ptr:(viewpoint base f).indices 150122=out.indices 150122:=sim.idx 150122
  have actual:storedParent n base f=readMatrix parent.memory (parent.indices 91063) n*
      readMatrix s.memory (parent.indices 91065) n*readMatrix parent.memory (parent.indices 91064) n:=by
    unfold storedParent
    rw [mem,ptr,addr,mat]
    change readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91063) n*
      readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91065) n*
      readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91064) n=_
    rw [ins.matrixAddr 91063 (Or.inl rfl),ins.matrixAddr 91065 (Or.inr (Or.inr rfl)),ins.matrixAddr 91064 (Or.inr (Or.inl rfl)),
      ins.basis 91063 (Or.inl rfl),ins.basis 91064 (Or.inr rfl)]
  refine ⟨t,f,ef,hf,ct,ptr.trans addr,?_,?_⟩
  · intro j hj
    rw [ptr,addr] at hj
    exact (congrFun mem j).trans (frame j (Or.inr hj))
  intro e z
  rw [actual]
  exact restored_matrix hm A sel parent old shifted written data wr e

end NLARootAssemblyGridOrigin
end
