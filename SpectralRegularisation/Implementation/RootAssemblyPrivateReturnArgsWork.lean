module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateEntry NLARootAssemblyPrivateTransfer

/-- Number of real words in the public output E, eigenvalues, X, W. -/
def words (d : ℕ) := 6*(d*d)+2*d

def args (l k : Fin 4) : List Assignment := [
  .literal 3 0,.add 4 0 3,.literal 7 4,.literal 8 4,.literal 9 k.val,.literal 10 l.val,
  .sub 5 0 9,.add 0 5 10,.mul 5 (bank l 31) 7,.add 5 0 5,
  .mul 6 (bank l 150083) (bank l 150083),.literal 9 6,.mul 6 6 9,
  .add 10 (bank l 150083) (bank l 150083),.add 6 6 10,
  .add (bank l 150100) (bank l 31) 3,.add (bank l 31) (bank l 150100) 6]

def returnProgram (l k : Fin 4) := sequenceProgram (program (args l k)) transfer

theorem return_args (l k : Fin 4) (s : MachineState) (a d frontier : ℕ)
    (offset : s.indices 0=a+k.val) (stride : s.indices 2=4)
    (fr : s.indices (bank l 31)=frontier) (dim : s.indices (bank l 150083)=d) :
    let u:=run (args l k) {s with pc:=0}
    u.indices 4=a+k.val ∧ u.indices 5=a+l.val+4*frontier ∧ u.indices 6=words d ∧ u.indices 7=4 ∧
    u.indices 8=4 ∧ u.indices 0=a+l.val ∧ u.indices 2=4 ∧
    u.indices (bank l 150100)=frontier ∧ u.indices (bank l 31)=frontier+words d ∧
    ∀ j,32 ≤ j → j≠bank l 150100 → j≠bank l 31 → u.indices j=s.indices j := by
  intro u
  have high (x : Fin 4) (i : ℕ) : 32 ≤ bank x i:=by unfold bank;omega
  have simpNe (x : Fin 4) (i j : ℕ) (h : j<32) : bank x i≠j := by have:=high x i;omega
  have simpNe' (x : Fin 4) (i j : ℕ) (h : j<32) : j≠bank x i := (simpNe x i j h).symm
  have rest (i : ℕ) (big : 32 ≤ i) (ne : i≠bank l 150100) (ne' : i≠bank l 31) : u.indices i=s.indices i := by
    apply run_index_outside
    simp [args,destination,ne,ne'];omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rest⟩ <;>
    simp (disch := decide) [u,args,run,applyAssignment,destination,value,Function.update_apply,
      simpNe,simpNe',offset,stride,fr,dim,words,two_mul,Nat.mul_comm] <;> ring

end NLARootAssemblyPrivateReturn
end
