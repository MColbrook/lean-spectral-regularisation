module

public import SpectralRegularisation.Implementation.RootTerminalNominalVectorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLANaturalIndexCode

def baseSlot (row : Bool) := if row then 129023 else 129022
def stride (row : Bool) (n : ℕ) := if row then 1 else n
def offset (row : Bool) (n i : ℕ) := if row then 2*(n*i) else 2*i
def tmpOffset (row : Bool) : ℕ := if row then 2 else 6
def outOffset (row : Bool) : ℕ := if row then 4 else 8
def choice (row : Bool) := if row then 129031 else 129032

def argCode (row : Bool) : List Assignment := [
  .literal 6 0,.literal 7 1,.add 129000 129020 6,
  .mul 129006 129020 129021,.add 129007 (if row then 129006 else 129021) (if row then 129006 else 129021),
  .add 129001 (baseSlot row) 129007,.add 129004 (if row then 7 else 129020) 6,
  .literal 129008 (tmpOffset row),.literal 129009 (outOffset row),
  .mul 129008 129008 129020,.mul 129009 129009 129020,.add 129002 129024 129008,.add 129003 129024 129009]
def scalarCopy (row : Bool) : Program := [.copy 129001 (choice row) 1,.halt]
def setupVector (row : Bool) : Program := sequenceProgram (program (argCode row)) (scalarCopy row)
def selectedVector (row : Bool) : Program := sequenceProgram (setupVector row) vectorProgram

theorem setup_correct (row : Bool) (s : MachineState) (pc : s.pc=0) :
    ∃ a,execute (setupVector row) 15 s=some a ∧ Halted (setupVector row) a ∧
      a.indices 129000=s.indices 129020 ∧
      a.indices 129001=s.indices (baseSlot row)+offset row (s.indices 129020) (s.indices 129021) ∧
      a.indices 129002=s.indices 129024+tmpOffset row*s.indices 129020 ∧
      a.indices 129003=s.indices 129024+outOffset row*s.indices 129020 ∧
      a.indices 129004=stride row (s.indices 129020) ∧ a.registers 129001=s.registers (choice row) ∧
      a.memory=s.memory ∧ (∀ k,129020≤k → a.indices k=s.indices k) ∧
      (∀ k,129020≤k → a.registers k=s.registers k) := by
  let mid:=run (argCode row) s
  let u:={mid with pc:=0}
  let v:={u with pc:=1,registers:=Function.update u.registers 129001 (u.registers (choice row))}
  have e1:=program_correct (argCode row) s pc
  have e2 : execute (scalarCopy row) 1 u=some v:=by simp [v,u,execute,scalarCopy,step]
  have h2 : Halted (scalarCopy row) v:=rfl
  have regs : mid.registers=s.registers:=run_reals _ _
  have em : mid.memory=s.memory:=run_memory _ _
  have ports : mid.indices 129000=s.indices 129020 ∧
      mid.indices 129001=s.indices (baseSlot row)+offset row (s.indices 129020) (s.indices 129021) ∧
      mid.indices 129002=s.indices 129024+tmpOffset row*s.indices 129020 ∧
      mid.indices 129003=s.indices 129024+outOffset row*s.indices 129020 ∧
      mid.indices 129004=stride row (s.indices 129020) := by
    cases row <;> simp [argCode,mid,run,applyAssignment,destination,value,baseSlot,stride,offset,tmpOffset,outOffset,two_mul]
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ (show execute (program (argCode row)) 13 s=some mid from e1.1) e1.2.1 e2,
    halted_sequence _ _ _ h2,ports.1,ports.2.1,ports.2.2.1,ports.2.2.2.1,ports.2.2.2.2,?_,em,?_,?_⟩
  · change v.registers 129001=_
    simp [v,u,regs]
  · intro k hk
    change mid.indices k=_
    cases row <;> simp only [argCode,mid,run,applyAssignment,destination,value] <;>
      repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    change v.registers k=_
    simp [v,u,regs,Function.update_of_ne (by omega : k≠129001)]

theorem selected_vector (row : Bool) (s : MachineState) (pc : s.pc=0)
    (hn : 1≤s.indices 129020) (hi : s.indices 129021<s.indices 129020)
    (span : s.indices (baseSlot row)+2*(s.indices 129020*s.indices 129020)≤s.indices 129024)
    (safe : 0<s.registers (choice row)) :
    let n:=s.indices 129020
    let i:=s.indices 129021
    let src:=s.indices (baseSlot row)+offset row n i
    let tmp:=s.indices 129024+tmpOffset row*n
    let out:=s.indices 129024+outOffset row*n
    let c:=s.registers (choice row)
    ∃ t f,execute (selectedVector row) t s=some f ∧ Halted (selectedVector row) f ∧ t≤83*n+73 ∧
      (∀ j,j<n → NLAPolynomialDegree.readComplex f.memory out j =
        star (NLAPolynomialDegree.readComplex s.memory src (j*stride row n))/((2*c:ℝ):ℂ)) ∧
      (∀ k,(k<tmp ∨ tmp+2*n≤k) → (k<out ∨ out+2*n≤k) → f.memory k=s.memory k) ∧
      (∀ k,129020≤k → f.indices k=s.indices k) ∧ (∀ k,129020≤k → f.registers k=s.registers k) := by
  intro n i src tmp out c
  obtain ⟨a,er,hr,n0,s0,t0,o0,wd,cc,am,ai,ar⟩:=setup_correct row s pc
  let u:={a with pc:=0}
  have w : 1≤a.indices 129004 := by rw [wd];cases row <;> simp [stride,hn]
  have gs : a.indices 129001+a.indices 129000*(2*a.indices 129004)≤a.indices 129002 := by
    rw [s0,n0,wd,t0]
    change s.indices (baseSlot row)+offset row n i+n*(2*stride row n)≤s.indices 129024+tmpOffset row*n
    change i<n at hi
    change s.indices (baseSlot row)+2*(n*n)≤s.indices 129024 at span
    cases row
    · simp only [offset,stride,tmpOffset,Bool.false_eq_true,ite_false]
      nlinarith
    · simp only [offset,stride,tmpOffset,ite_true]
      nlinarith [Nat.mul_le_mul_left n (Nat.le_of_lt_succ (show i+1<n+1 by omega))]
  have cs : a.indices 129002+2*a.indices 129000≤a.indices 129003 := by
    rw [t0,n0,o0];cases row <;> simp [tmpOffset,outOffset] <;> omega
  obtain ⟨k,f,ef,hf,cost,words,mem,indices,regs⟩:=vector_correct u rfl (cc ▸ safe) w gs cs
  change k≤83*a.indices 129000+57 at cost
  rw [n0] at cost
  refine ⟨15+1+k,_,execute_sequence _ _ _ _ _ _ _ er hr ef,halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_⟩
  · intro j hj
    have word:=words j (n0 ▸ hj)
    change NLAPolynomialDegree.readComplex f.memory (a.indices 129003) j=star (NLAPolynomialDegree.readComplex
      a.memory (a.indices 129001) (j*a.indices 129004))/((2*a.registers 129001:ℝ):ℂ) at word
    rw [o0,s0,am,wd,cc] at word
    exact word
  · intro k hTmp hOut
    apply (mem k ?_ ?_).trans (congrFun am k)
    · simpa only [u,t0,n0] using hTmp
    · simpa only [u,o0,n0] using hOut
  · intro k hk
    exact (indices k (by omega)).trans (ai k hk)
  · intro k hk
    exact (regs k (by omega)).trans (ar k hk)
end NLARootTerminalNominal
end
