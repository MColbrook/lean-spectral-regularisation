module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateUpdateWork
public import SpectralRegularisation.Implementation.RootAssemblyCoordinatePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateWrite
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters
open NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean

/-- Zero the whole trial column, then write one real word in the coordinate indexed by
register 150000. Each address uses ordinary index registers and row-major storage. -/
def writer : Program := [
  .literal 194 0 1,.literal 195 1 2,.indexMul 147601 92010 92092 3,
  .indexAdd 147601 92001 147601 4,.indexLiteral 147602 0 5,
  .indexBranchLT 147602 92000 6 11,.write 147601 194 7,
  .indexAdd 147603 147601 92091 8,.write 147603 194 9,
  .indexAdd 147601 147601 92007 10,.indexAdd 147602 147602 92091 5,
  .indexMul 147601 150000 92007 12,.indexMul 147603 92010 92092 13,
  .indexAdd 147601 147601 147603 14,.indexAdd 147601 147601 92001 15,
  .write 147601 195 16,.halt]

def word (n base j i : ℕ) := base+2*j+2*n*i

def cleared (n base j : ℕ) (b : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0 => b
  | r+1 => Function.update (Function.update (cleared n base j b r) (word n base j r) 0) (word n base j r+1) 0

def written (n base j k : ℕ) (b : ℕ→ℝ) :=
  Function.update (cleared n base j b n) (word n base j k) 1

def head (s : MachineState) : MachineState :=
  {s with
    pc := 5
    registers := Function.update (Function.update s.registers 194 0) 195 1
    indices := Function.update (Function.update s.indices 147601 (s.indices 92001+s.indices 92010*s.indices 92092)) 147602 0}

def advance (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update s.indices 147603 (s.indices 147601+1))
      147601 (s.indices 147601+s.indices 92007)) 147602 (s.indices 147602+1)
    memory := Function.update (Function.update s.memory (s.indices 147601) 0) (s.indices 147601+1) 0}

def finish (s : MachineState) : MachineState :=
  let offset:=s.indices 92010*s.indices 92092
  let a:=s.indices 150000*s.indices 92007+offset+s.indices 92001
  {s with
    pc := 16
    indices := Function.update (Function.update s.indices 147603 offset) 147601 a
    memory := Function.update s.memory a 1}

theorem head_run (s : MachineState) (pc : s.pc=0) : execute writer 5 s=some (head s) := by
  simp [execute,step,writer,pc,head]

theorem advance_run (s : MachineState) (pc : s.pc=5) (lt : s.indices 147602<s.indices 92000)
    (one : s.indices 92091=1) (zero : s.registers 194=0) :
    execute writer 6 s=some (advance s) := by
  simp [execute,step,writer,pc,lt,one,zero,advance]

theorem finish_run (s : MachineState) (pc : s.pc=5) (le : s.indices 92000≤s.indices 147602)
    (one : s.registers 195=1) : execute writer 6 s=some (finish s) ∧ Halted writer (finish s) := by
  simp [execute,step,writer,pc,not_lt.mpr le,one,finish,Halted]
  funext q
  by_cases h0 : q=147601 <;> by_cases h1 : q=147603 <;> simp [h0,h1]

structure Cursor (n base j r : ℕ) (s m : MachineState) : Prop where
  pc : m.pc=5
  row : m.indices 147602=r
  address : m.indices 147601=word n base j r
  memory : m.memory=cleared n base j s.memory r
  zero : m.registers 194=0
  one : m.registers 195=1
  indices : ∀ i : ℕ, i≠147601 → i≠147602 → i≠147603 → m.indices i=s.indices i

theorem rows (n base j : ℕ) (s : MachineState) (pc : s.pc=0)
    (hn : s.indices 92000=n) (hb : s.indices 92001=base) (hj : s.indices 92010=j)
    (hs : s.indices 92007=2*n) (ho : s.indices 92091=1) (ht : s.indices 92092=2)
    (r : ℕ) (hr : r≤n) :
    ∃ m,execute writer (5+6*r) s=some m ∧ Cursor n base j r s m := by
  induction r with
  | zero =>
    refine ⟨head s,head_run s pc,?_⟩
    constructor <;> simp [head,cleared,word,hb,hj,ht,Nat.mul_comm]
    intro i hi hj hk;simp [hi,hj]
  | succ r ih =>
    obtain ⟨m,em,h⟩:=ih (by omega)
    have static (q : ℕ) (a : q≠147601) (b : q≠147602) (c : q≠147603) := h.indices q a b c
    have en : m.indices 92000=n := (static _ (by decide) (by decide) (by decide)).trans hn
    have eo : m.indices 92091=1 := (static _ (by decide) (by decide) (by decide)).trans ho
    have es : m.indices 92007=2*n := (static _ (by decide) (by decide) (by decide)).trans hs
    have ea:=advance_run m h.pc (by rw [en,h.row];omega) eo h.zero
    have ex:=NLAScalarTrialSelector.execute_trans writer (5+6*r) 6 s m (advance m) em ea
    refine ⟨advance m,by convert ex using 2 <;> omega,?_⟩
    constructor
    · rfl
    · simp [advance,h.row]
    · simp [advance,h.address,es,word,Nat.mul_succ,Nat.add_assoc]
    · simp [advance,h.address,h.memory,cleared]
    · exact h.zero
    · exact h.one
    · intro i hi hj hk;simpa [advance,hi,hj,hk] using h.indices i hi hj hk

theorem write_words (n base j k : ℕ) (s : MachineState) (pc : s.pc=0)
    (hn : s.indices 92000=n) (hb : s.indices 92001=base) (hj : s.indices 92010=j)
    (hs : s.indices 92007=2*n) (ho : s.indices 92091=1) (ht : s.indices 92092=2)
    (hk : s.indices 150000=k) :
    ∃ m,execute writer (6*n+11) s=some m ∧ Halted writer m ∧ m.memory=written n base j k s.memory := by
  obtain ⟨m,em,h⟩:=rows n base j s pc hn hb hj hs ho ht n le_rfl
  have static (q : ℕ) (a : q≠147601) (b : q≠147602) (c : q≠147603) := h.indices q a b c
  have en : m.indices 92000=n := (static _ (by decide) (by decide) (by decide)).trans hn
  obtain ⟨ef,hf⟩:=finish_run m h.pc (by rw [en,h.row]) h.one
  have ex:=NLAScalarTrialSelector.execute_trans writer (5+6*n) 6 s m (finish m) em ef
  refine ⟨_,by convert ex using 2 <;> omega,hf,?_⟩
  change Function.update m.memory _ 1=_
  rw [h.memory]
  simp [written,word,static 150000 (by decide) (by decide) (by decide),hk,
    static 92007 (by decide) (by decide) (by decide),hs,static 92010 (by decide) (by decide) (by decide),hj,
    static 92092 (by decide) (by decide) (by decide),ht,static 92001 (by decide) (by decide) (by decide),hb,
    Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.add_assoc]

end NLARootAssemblyCoordinateWrite
end
