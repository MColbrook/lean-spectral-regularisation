module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateEntryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateTransfer NLARootAssemblyPrivateEntry

def args (l k : Fin 4) : List Assignment := [
  .literal 3 0,.literal 7 4,.literal 8 4,.literal 9 l.val,.literal 10 k.val,
  .mul 4 (bank l 150087) 7,.add 4 0 4,.sub 5 0 9,.add 5 5 10,
  .add 0 5 3,.add (bank k 0) (bank l 150083) 3,
  .mul 6 (bank k 0) (bank k 0),.add 6 6 6,.literal 9 2,.add 6 6 9]

def descend (l k : Fin 4) : Program := sequenceProgram (program (args l k)) transfer

theorem different_class (l k : Fin 4) (ne : l≠k) (a i j : ℕ) :
    a+l.val+4*i≠a+k.val+4*j := by
  have neq : l.val≠k.val:=fun e=>ne (Fin.ext e)
  have := l.isLt
  have := k.isLt
  omega

theorem args_correct (l k : Fin 4) (s : MachineState) (a d ptr : ℕ)
    (offset : s.indices 0=a+l.val) (stride : s.indices 2=4)
    (packet : s.indices (bank l 150087)=ptr) (dim : s.indices (bank l 150083)=d) :
    let u:=run (args l k) {s with pc:=0}
    u.indices 4=a+l.val+4*ptr ∧ u.indices 5=a+k.val ∧ u.indices 6=NLALiteralInputCopy.length d ∧
    u.indices 7=4 ∧ u.indices 8=4 ∧ u.indices 0=a+k.val ∧ u.indices 2=4 ∧ u.indices (bank k 0)=d ∧
    ∀ j,32 ≤ j → j≠bank k 0 → u.indices j=s.indices j := by
  intro u
  have high (x : Fin 4) (i : ℕ) : 32≤bank x i:=by unfold bank;omega
  have dd : bank l 150083≠bank k 0:=by unfold bank;have:=k.isLt;omega
  have pp : bank l 150087≠bank k 0:=by unfold bank;have:=k.isLt;omega
  have simpNe (x : Fin 4) (i j : ℕ) (h : j<32) : bank x i≠j := by have:=high x i;omega
  have simpNe' (x : Fin 4) (i j : ℕ) (h : j<32) : j≠bank x i := (simpNe x i j h).symm
  have rest (i : ℕ) (big : 32 ≤ i) (ne : i≠bank k 0) : u.indices i=s.indices i := by
    apply run_index_outside
    simp [args,destination,ne]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rest⟩ <;>
    simp (disch := decide) [u,args,run,applyAssignment,destination,value,Function.update_apply,
      simpNe,simpNe',dd,pp,offset,stride,packet,dim,NLALiteralInputCopy.length,Nat.mul_comm,two_mul]

end NLARootAssemblyPrivateDescent
end
