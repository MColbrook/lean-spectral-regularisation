module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation

/-- Add the returned complex shift in registers 8 and 13 to a strided
diagonal of complex words. Source and destination are the same diagonal. -/
def diagonalShift : Program :=
  [.indexLiteral 113 1 1,.indexLiteral 117 0 2,.indexBranchLT 117 114 3 12,
   .read 0 111 4,.add 0 0 8 5,.indexAdd 116 111 113 6,
   .read 1 116 7,.add 1 1 13 8,.write 111 0 9,.write 116 1 10,
   .indexAdd 111 111 115 11,.indexAdd 117 117 113 2,.halt]

def bumped (f : MachineState) : MachineState :=
  let a:=f.indices 111
  let re:=f.memory a+f.registers 8
  let im:=f.memory (a+1)+f.registers 13
  { pc:=2
    registers:=Function.update (Function.update f.registers 0 re) 1 im
    indices:=Function.update (Function.update (Function.update f.indices 116 (a+1)) 111 (a+f.indices 115)) 117 (f.indices 117+1)
    memory:=Function.update (Function.update f.memory a re) (a+1) im}

theorem diagonal_step (f:MachineState) (pc:f.pc=2) (one:f.indices 113=1) (go:f.indices 117<f.indices 114) :
    execute diagonalShift 10 f=some (bumped f) := by
  simp [execute,step,diagonalShift,pc,one,go,bumped]

structure Diagonal (s : MachineState) (k : ℕ) (f : MachineState) : Prop where
  pc : f.pc=2
  one : f.indices 113=1
  count : f.indices 117=k
  addr : f.indices 111=s.indices 111+k*s.indices 115
  ix : ∀ a,a≠111 → a≠113 → a≠116 → a≠117 → f.indices a=s.indices a
  reals : ∀ a,2≤a → f.registers a=s.registers a
  realWord : ∀ i,i<k → f.memory (s.indices 111+i*s.indices 115)=s.memory (s.indices 111+i*s.indices 115)+s.registers 8
  imagWord : ∀ i,i<k → f.memory (s.indices 111+i*s.indices 115+1)=s.memory (s.indices 111+i*s.indices 115+1)+s.registers 13
  frame : ∀ a,(∀ i,i<k → a≠s.indices 111+i*s.indices 115 ∧ a≠s.indices 111+i*s.indices 115+1) → f.memory a=s.memory a

theorem diagonal_succ {s f:MachineState} {k:ℕ} (d:Diagonal s k f) (stride:2≤s.indices 115) :
    Diagonal s (k+1) (bumped f) := by
  let w:=s.indices 115
  let a:=s.indices 111+k*w
  have fi:f.indices 111=a:=d.addr
  have wi:f.indices 115=w:=d.ix 115 (by decide) (by decide) (by decide) (by decide)
  have past {i:ℕ} (lt:i<k):s.indices 111+i*w+1<a:=by
    have le:=Nat.mul_le_mul_right w (show i+1≤k by omega)
    rw [Nat.add_mul,Nat.one_mul] at le
    change 2≤w at stride
    dsimp [a];omega
  have oldR:f.memory a=s.memory a:=d.frame _ (fun i hi=>by have :=past hi;change a≠s.indices 111+i*w ∧ a≠s.indices 111+i*w+1;omega)
  have oldI:f.memory (a+1)=s.memory (a+1):=d.frame _ (fun i hi=>by have :=past hi;change a+1≠s.indices 111+i*w ∧ a+1≠s.indices 111+i*w+1;omega)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [bumped] using d.one
  · simp [bumped,d.count]
  · simp [bumped,d.addr,wi,w,Nat.add_mul,Nat.add_assoc]
  · intro j h1 h2 h3 h4
    simpa [bumped,h1,h3,h4] using d.ix j h1 h2 h3 h4
  · intro j hj
    have h0:j≠0:=by omega
    have h1:j≠1:=by omega
    simpa [bumped,h0,h1] using d.reals j hj
  · intro i hi
    by_cases h:i=k
    · subst i;change (bumped f).memory a=_
      simp [bumped,fi,oldR,d.reals 8 (by decide)];rfl
    · have hp:=past (show i<k by omega)
      have ne:s.indices 111+i*w≠a:=by omega
      have ne':s.indices 111+i*w≠a+1:=by omega
      change (bumped f).memory (s.indices 111+i*w)=_
      simpa [bumped,fi,ne,ne'] using d.realWord i (by omega)
  · intro i hi
    by_cases h:i=k
    · subst i;change (bumped f).memory (a+1)=_
      simp [bumped,fi,oldI,d.reals 13 (by decide)];rfl
    · have hp:=past (show i<k by omega)
      have ne:s.indices 111+i*w+1≠a:=by omega
      have ne':s.indices 111+i*w+1≠a+1:=by omega
      change (bumped f).memory (s.indices 111+i*w+1)=_
      simp only [bumped,fi,Function.update_of_ne ne',Function.update_of_ne ne]
      exact d.imagWord i (by omega)
  · intro j hj
    obtain ⟨ne,ne'⟩:=hj k (by omega)
    change j≠a at ne
    change j≠a+1 at ne'
    simpa [bumped,fi,ne,ne'] using d.frame j (fun i hi=>hj i (by omega))

end NLARootAssemblyShiftWrite
end
