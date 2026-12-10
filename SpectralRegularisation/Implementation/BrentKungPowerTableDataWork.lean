module

public import SpectralRegularisation.Implementation.BrentKungPowerTableCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableData
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerTableProgram NLABrentKungPowerTableAlgebra

def rowBase (e table j : ℕ) : ℕ := table+2*e*j

structure Inputs (e steps sbase mbase table B : ℕ) (s : MachineState) : Prop where
  degree : s.indices 2600=e
  stepCount : s.indices 2601=steps
  source : s.indices 2602=sbase
  modulus : s.indices 2603=mbase
  tableBase : s.indices 2604=table
  workspace : s.indices 2605=B

structure Cache (radix e steps sbase mbase table B j : ℕ) (s : MachineState) : Prop
    extends Inputs e steps sbase mbase table B s where
  one : s.indices 2700=1
  counter : s.indices 2701=j
  stride : s.indices 2703=2*e
  current : s.indices 2704=rowBase e table j
  next : s.indices 2705=rowBase e table (j+1)
  rows : s.indices 2706=steps+1
  workEnd : s.indices 2740=NLABrentKungModularProductProgram.workspaceEnd radix e B

structure Invariant (radix e steps sbase mbase table B : ℕ) (p M : Polynomial ℂ)
    (original : MachineState) (j : ℕ) (s : MachineState) : Prop
    extends Cache radix e steps sbase mbase table B j s where
  rowsCorrect : ∀ r≤j,∀ i<e,readComplex s.memory (rowBase e table r) i=
    (powerResidue M p r).coeff i
  sourceWords : ∀ i<e,readComplex s.memory sbase i=p.coeff i
  modulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i
  memoryFrame : ∀ x,(x<table ∨ table+tableWords e steps≤x) →
    (x<B ∨ NLABrentKungModularProductProgram.workspaceEnd radix e B≤x) →
    s.memory x=original.memory x
  indexFrame : ∀ r,2760≤r → s.indices r=original.indices r
  realFrame : ∀ r,32≤r → s.registers r=original.registers r

theorem rowBase_zero (e table : ℕ) : rowBase e table 0=table := by simp [rowBase]

theorem rowBase_succ (e table j : ℕ) : rowBase e table (j+1)=rowBase e table j+2*e := by
  unfold rowBase
  ring

theorem row_span_le (e table r j : ℕ) (hr : r<j) :
    rowBase e table r+2*e≤rowBase e table j := by
  rw [←rowBase_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2*e) (by omega)) table

theorem row_span_in_table (e steps table r : ℕ) (hr : r≤steps) :
    rowBase e table r+2*e≤table+tableWords e steps := by
  rw [←rowBase_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2*e) (by omega)) table

theorem row_word_in_table (e steps table r i : ℕ) (hr : r≤steps) (hi : i<e) :
    table≤rowBase e table r+2*i ∧ rowBase e table r+2*i+1<table+tableWords e steps := by
  have hEnd := row_span_in_table e steps table r hr
  have hStart : table≤rowBase e table r := Nat.le_add_right _ _
  omega

theorem source_word_outside_table (e steps table source count i : ℕ)
    (hSep : source+2*count≤table ∨ table+tableWords e steps≤source) (hi : i<count) :
    (source+2*i<table ∨ table+tableWords e steps≤source+2*i) ∧
    (source+2*i+1<table ∨ table+tableWords e steps≤source+2*i+1) := by
  rcases hSep with h|h
  · exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

theorem inputs_of_high_frame (e steps sbase mbase table B : ℕ) (s t : MachineState)
    (h : Inputs e steps sbase mbase table B s)
    (hFrame : ∀ r,2560≤r → t.indices r=s.indices r) :
    Inputs e steps sbase mbase table B t := by
  exact ⟨(hFrame 2600 (by decide)).trans h.degree,(hFrame 2601 (by decide)).trans h.stepCount,
    (hFrame 2602 (by decide)).trans h.source,(hFrame 2603 (by decide)).trans h.modulus,
    (hFrame 2604 (by decide)).trans h.tableBase,(hFrame 2605 (by decide)).trans h.workspace⟩

theorem cache_of_high_frame (radix e steps sbase mbase table B j : ℕ) (s t : MachineState)
    (h : Cache radix e steps sbase mbase table B j s)
    (hFrame : ∀ r,2560≤r → t.indices r=s.indices r) :
    Cache radix e steps sbase mbase table B j t := by
  exact ⟨inputs_of_high_frame e steps sbase mbase table B s t h.toInputs hFrame,
    (hFrame 2700 (by decide)).trans h.one,(hFrame 2701 (by decide)).trans h.counter,
    (hFrame 2703 (by decide)).trans h.stride,(hFrame 2704 (by decide)).trans h.current,
    (hFrame 2705 (by decide)).trans h.next,(hFrame 2706 (by decide)).trans h.rows,
    (hFrame 2740 (by decide)).trans h.workEnd⟩

end NLABrentKungPowerTableData
