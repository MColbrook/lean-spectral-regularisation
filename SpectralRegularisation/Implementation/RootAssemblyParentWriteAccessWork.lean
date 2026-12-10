module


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

def WrittenBlock (n m base:ℕ) (parent old shifted final:MachineState) : Prop :=
  let loc:=parent.indices 91065
  let T:=readMatrix parent.memory loc n
  let F:=readMatrix (viewpoint base final).memory loc n
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  (∀ a b:Fin n,a.val<m ∨ b.val<m → F a b=T a b) ∧
  F.submatrix (trailing n m) (trailing n m)=newBlock n m parent (response 0 base (n-m) old) z

theorem write_at_access (n m base:ℕ) (hm:m≤n) (parent old shifted:MachineState)
    (access:Access n m parent (viewpoint base old)) (tr:Transport base old shifted) :
    ∃ t f,execute (instructions 0 0 writeTrailing) (3*t) {shifted with pc:=0}=some f ∧
      Halted (instructions 0 0 writeTrailing) f ∧ t≤18*(n-m)*(n-m)+15*(n-m)+35 ∧ WrittenBlock n m base parent old shifted f := by
  let v:=viewpoint base old
  let s:=viewpoint base shifted
  let d:=n-m
  have n':s.indices 150082=n:=(tr.indices _ (by decide) (by decide)).trans access.dimension
  have d':s.indices 114013=d:=(tr.indices _ (by decide) (by decide)).trans access.childOrder
  have baseOld:v.indices 91065=parent.indices 91065:=access.matrices _ (Or.inr (Or.inr rfl))
  have baseNew:s.indices 91065=v.indices 91065:=tr.indices _ (by decide) (by decide)
  have oldPtr:s.indices 150100=v.indices 150100:=tr.indices _ (by decide) (by decide)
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
  refine ⟨t,f,ef,halt,ct,?_⟩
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
