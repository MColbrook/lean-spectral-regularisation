module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableData
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram

def rowBase (e table j : ℕ) : ℕ := table+2*e*j

def rowPolynomial (e : ℕ) (q M : Polynomial ℂ) : Polynomial ℂ :=
  NLABrentKungLaurentAlgebra.laurentRow e ((M.derivative*q)%M) M

structure Inputs (e rows source mbase output B : ℕ) (s : MachineState) : Prop where
  degree : s.indices 3100=e
  rowCount : s.indices 3101=rows
  sourceBase : s.indices 3102=source
  modulus : s.indices 3103=mbase
  outputBase : s.indices 3104=output
  workspace : s.indices 3105=B

structure Cache (radix e rows source mbase output B j : ℕ) (s : MachineState) : Prop
    extends Inputs e rows source mbase output B s where
  counter : s.indices 3130=j
  one : s.indices 3131=1
  stride : s.indices 3133=2*e
  currentSource : s.indices 3134=rowBase e source j
  currentOutput : s.indices 3135=rowBase e output j
  workEnd : s.indices 3140=NLABrentKungRawLaurentRowArena.arenaEnd radix e B

structure Invariant (radix e rows source mbase output B : ℕ) (q : ℕ → Polynomial ℂ)
    (M : Polynomial ℂ) (original : MachineState) (j : ℕ) (s : MachineState) : Prop
    extends Cache radix e rows source mbase output B j s where
  sourceWords : ∀ r<rows,∀ i<e,readComplex s.memory (rowBase e source r) i=(q r).coeff i
  modulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i
  rowsCorrect : ∀ r<j,∀ i<e,readComplex s.memory (rowBase e output r) i=(rowPolynomial e (q r) M).coeff i
  memoryFrame : ∀ x,(x<output ∨ output+tableWords e rows≤x) →
    (x<B ∨ NLABrentKungRawLaurentRowArena.arenaEnd radix e B≤x) → s.memory x=original.memory x
  indexFrame : ∀ r,3160≤r → s.indices r=original.indices r
  realFrame : ∀ r,32≤r → s.registers r=original.registers r

theorem rowBase_zero (e table : ℕ) : rowBase e table 0=table := by simp [rowBase]

theorem rowBase_succ (e table j : ℕ) : rowBase e table (j+1)=rowBase e table j+2*e := by
  unfold rowBase
  ring

theorem row_span_le (e table r j : ℕ) (hr : r<j) : rowBase e table r+2*e≤rowBase e table j := by
  rw [←rowBase_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2*e) (by omega)) table

theorem row_span_in_table (e rows table r : ℕ) (hr : r<rows) :
    rowBase e table r+2*e≤table+tableWords e rows := by
  rw [←rowBase_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2*e) (by omega)) table

theorem row_word_in_table (e rows table r i : ℕ) (hr : r<rows) (hi : i<e) :
    table≤rowBase e table r+2*i ∧ rowBase e table r+2*i+1<table+tableWords e rows := by
  have hEnd := row_span_in_table e rows table r hr
  have hStart : table≤rowBase e table r := Nat.le_add_right _ _
  omega

theorem Cache.transfer (radix e rows source mbase output B j : ℕ) {s t : MachineState}
    (h : Cache radix e rows source mbase output B j s)
    (hFrame : ∀ r,3060≤r → t.indices r=s.indices r) : Cache radix e rows source mbase output B j t :=
  ⟨⟨(hFrame 3100 (by decide)).trans h.degree,(hFrame 3101 (by decide)).trans h.rowCount,
    (hFrame 3102 (by decide)).trans h.sourceBase,(hFrame 3103 (by decide)).trans h.modulus,
    (hFrame 3104 (by decide)).trans h.outputBase,(hFrame 3105 (by decide)).trans h.workspace⟩,
    (hFrame 3130 (by decide)).trans h.counter,(hFrame 3131 (by decide)).trans h.one,
    (hFrame 3133 (by decide)).trans h.stride,(hFrame 3134 (by decide)).trans h.currentSource,
    (hFrame 3135 (by decide)).trans h.currentOutput,(hFrame 3140 (by decide)).trans h.workEnd⟩

end NLABrentKungLaurentTableData
