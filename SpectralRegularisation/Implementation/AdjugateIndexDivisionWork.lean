module

public import SpectralRegularisation

@[expose] public section

noncomputable section
namespace NLAAdjugateIndexDivision
open DeterministicSpectralRegularisation

def divisionProgram : Program :=
 [.indexLiteral 6 1 1,.indexLiteral 2 0 2,.indexSub 3 0 2 3,
 .indexBranchLT 3 1 6 4,.indexSub 3 3 1 5,.indexAdd 2 2 6 3,.halt]

def loopResult (s : MachineState) (q r : ℕ) : MachineState :=
 {s with pc:=6,indices:=Function.update (Function.update s.indices 3 r) 2 (s.indices 2+q)}

theorem loop_execute (q b r : ℕ) (s : MachineState)
 (hp : s.pc=3) (hb : 0<b) (hr : r<b) (h1 : s.indices 1=b)
 (h3 : s.indices 3=q*b+r) (h6 : s.indices 6=1) :
 execute divisionProgram (3*q+1) s=some (loopResult s q r) := by
 induction q generalizing s with
 | zero =>
   have h3' : s.indices 3=r := by simpa using h3
   have hI : Function.update (Function.update s.indices 3 r) 2 (s.indices 2)=s.indices := by
    funext i
    by_cases hI : i=2
    · subst i;simp
    · by_cases hJ : i=3
      · subst i;simp [h3']
      · simp [hI,hJ]
   simp [execute,step,divisionProgram,hp,h1,h3',hr,loopResult,hI]
 | succ q ih =>
   let t : MachineState:={s with pc:=3,indices:=Function.update (Function.update s.indices 3 (q*b+r)) 2 (s.indices 2+1)}
   have hNo : ¬s.indices 3<s.indices 1 := by rw [h3,h1]; nlinarith
   have hSub : (q.succ*b+r)-b=q*b+r := by rw [Nat.succ_mul];omega
   let a : MachineState:={s with pc:=4}
   let v : MachineState:={s with pc:=5,indices:=Function.update s.indices 3 (s.indices 3-s.indices 1)}
   have he0 : execute divisionProgram 1 s=some a := by
    simp [execute,step,divisionProgram,hp,hNo,a]
   have he1 : execute divisionProgram 1 a=some v := by
    simp [execute,step,divisionProgram,a,v]
   have he2 : execute divisionProgram 1 v=some t := by
    simp [execute,step,divisionProgram,v,t,h3,h1,h6,hSub]
   have he : execute divisionProgram 3 s=some t := by
    change execute divisionProgram (1+(1+1)) s=some t
    rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some]
    exact he2
   have ht1 : t.indices 1=b := by simp [t,h1]
   have ht3 : t.indices 3=q*b+r := by simp [t]
   have ht6 : t.indices 6=1 := by simp [t,h6]
   have hrec:=ih t rfl ht1 ht3 ht6
   have hResult : loopResult t q r=loopResult s q.succ r := by
    dsimp only [loopResult,t]
    congr 1
    funext i
    by_cases hI : i=2
    · subst i;simp [loopResult,t,Nat.add_assoc,Nat.add_comm]
    · by_cases hJ : i=3
      · subst i;simp [loopResult,t,hI]
      · simp [loopResult,t,hI,hJ]
   have hClock : 3*q.succ+1=3+(3*q+1) := by omega
   rw [hClock,execute_add,he,Option.bind_some,hrec,hResult]

def setupState (s : MachineState) : MachineState :=
 {s with pc:=3,indices:=Function.update (Function.update (Function.update s.indices 6 1) 2 0) 3 (s.indices 0)}

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
 execute divisionProgram 3 s=some (setupState s) := by
 simp [execute,step,divisionProgram,hp,setupState]

theorem divisionProgram_correct (a b : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=a) (h1 : s.indices 1=b) (hb : 0<b) :
 ∃ ticks final,execute divisionProgram ticks s=some final ∧ Halted divisionProgram final ∧
 ticks=3*(a/b)+4 ∧ final.indices 2=a/b ∧ final.indices 3=a%b ∧
 final.memory=s.memory ∧ final.registers=s.registers ∧
 (∀ i,7 ≤ i → final.indices i=s.indices i) := by
 let t:=setupState s
 have ht1 : t.indices 1=b := by simp [t,setupState,h1]
 have ht3 : t.indices 3=(a/b)*b+a%b := by
  simp [t,setupState,h0,Nat.mul_comm,Nat.div_add_mod]
 have ht6 : t.indices 6=1 := by simp [t,setupState]
 have he:=loop_execute (a/b) b (a%b) t rfl hb (Nat.mod_lt _ hb) ht1 ht3 ht6
 have hs:=setup_execute s hp
 have hex : execute divisionProgram (3+(3*(a/b)+1)) s=some (loopResult t (a/b) (a%b)) := by
  rw [execute_add,hs,Option.bind_some]
  exact he
 refine ⟨3+(3*(a/b)+1),loopResult t (a/b) (a%b),hex,?_,by omega,?_,?_,rfl,rfl,?_⟩
 · simp [Halted,loopResult,divisionProgram]
 · simp [loopResult,t,setupState]
 · simp [loopResult,t,setupState]
 · intro i hi
   simp [loopResult,t,setupState,show i≠2 by omega,show i≠3 by omega,show i≠6 by omega]

end NLAAdjugateIndexDivision
end
