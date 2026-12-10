module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralBasisProvenanceWork
public import SpectralRegularisation.Implementation.RootAssemblyReturnedChildBasesWork
public import SpectralRegularisation.Implementation.RootAssemblyPrepareChildBasisWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateReturn NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite

def choiceBasis {d:ℕ} (b:Bool) (o:Output d):CMatrix d:=if b then o.inverseEigenbasis else o.eigenbasis
def parentPointer (i:ℕ):Prop:=i=91065 ∨ i=91063 ∨ i=91064

/-- All five remaining basis operands in their original stored locations:
the parent's triangular matrix and two similarities and the child's two
returned bases. Their spans end before the parent basis packet. -/
structure PhysicalOperands {n m:ℕ} (par s:MachineState) (o:Output (n-m)):Prop where
  dimension:s.indices 150082=n
  childOrder:s.indices 114013=n-m
  parentRead:∀ i,parentPointer i → readMatrix s.memory (s.indices i) n=readMatrix par.memory (par.indices i) n
  parentRoom:∀ i,parentPointer i → s.indices i+2*(n*n)≤s.indices 150136
  childRead:∀ b,readMatrix s.memory (childBasisAddress b (n-m) (s.indices 150100)) (n-m)=choiceBasis b o
  childRoom:∀ b,childBasisAddress b (n-m) (s.indices 150100)+(n-m)*(2*(n-m))≤s.indices 150136

theorem physical_operands {n m:ℕ} (a:ℕ) (par old f:MachineState)
    (access:Access n m par (viewpoint a old)) (tr:NeededTransport a old f)
    (cursor:(viewpoint a old).indices 31=(viewpoint a old).indices 150100+words (n-m))
    (ptr:(viewpoint a f).indices 150136=basisBase n (n-m) ((viewpoint a old).indices 150100)):
    PhysicalOperands par (viewpoint a f) (response 0 a (n-m) old):=by
  let d:=n-m
  let s:=viewpoint a f
  let v:=viewpoint a old
  have before:v.indices 31≤s.indices 150136:=by
    rw [ptr,cursor]
    change v.indices 150100+words d≤v.indices 150100+words d+4*(n*n)+2*n
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have oldPtr:s.indices 150100=v.indices 150100:=tr.indices _ (by simp [needed]) (by decide)
  have parentPtr (i:ℕ) (hi:parentPointer i):s.indices i=par.indices i:=by
    rcases hi with rfl|rfl|rfl
    · exact (tr.indices _ (by simp [needed]) (by decide)).trans (access.matrices _ (Or.inr (Or.inr rfl)))
    · exact (tr.indices _ (by simp [needed]) (by decide)).trans (access.matrices _ (Or.inl rfl))
    · exact (tr.indices _ (by simp [needed]) (by decide)).trans (access.matrices _ (Or.inr (Or.inl rfl)))
  have spans (i:ℕ) (hi:parentPointer i):par.indices i+2*(n*n)≤par.indices 31:=by
    apply access.spans
    rcases hi with rfl|rfl|rfl <;> simp
  have childSpan (b:Bool):childBasisAddress b d (v.indices 150100)+d*(2*d)≤v.indices 31:=by
    rw [cursor]
    change childBasisAddress b d (v.indices 150100)+d*(2*d)≤v.indices 150100+words d
    cases b <;> simp [childBasisAddress,childFactor,words] <;> nlinarith [Nat.zero_le (d*d)]
  obtain ⟨U,V⟩:=packet_bases a d old
  refine ⟨(tr.indices _ (by simp [needed]) (by decide)).trans access.dimension,
    (tr.indices _ (by simp [needed]) (by decide)).trans access.childOrder,?_,?_,?_,?_⟩
  · intro i hi
    rw [parentPtr i hi]
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (par.indices 31) _ _ (spans i hi)
    intro j h
    exact (tr.memory j (h.trans_le access.parentBelow)).trans (access.original j h)
  · intro i hi
    rw [parentPtr i hi]
    exact (spans i hi).trans (access.parentBelow.trans before)
  · intro b
    change readMatrix s.memory (childBasisAddress b d (s.indices 150100)) d=_
    rw [oldPtr]
    have room:=childSpan b
    rw [Nat.mul_left_comm d 2 d] at room
    have same:=NLARootSeedTriangularViews.readMatrix_prefix_eq d _ (v.indices 31) s.memory v.memory room (fun j hj=>tr.memory j hj)
    rw [same]
    cases b
    · exact U
    · exact V
  · intro b
    change childBasisAddress b d (s.indices 150100)+d*(2*d)≤s.indices 150136
    rw [oldPtr]
    exact (childSpan b).trans before

end NLARootAssemblyGridOrigin
end
