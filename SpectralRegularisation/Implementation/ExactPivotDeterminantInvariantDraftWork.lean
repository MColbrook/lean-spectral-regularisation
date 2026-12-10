module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantContractDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantAlgebraDraftWork

@[expose] public section

/-! Local matrix and memory invariants for the 137-instruction determinant program. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def leadingProduct (k arena j : ℕ) (memory : ℕ→ℝ) : ℂ :=
  ∏ i∈Finset.range j,readComplex memory arena (i*k+i)

structure Cached (k source arena : ℕ) (s : MachineState) : Prop where
  zero : s.indices 42600=0
  one : s.indices 42601=1
  two : s.indices 42602=2
  order : s.indices 42603=k
  source : s.indices 42604=source
  arena : s.indices 42605=arena
  entries : s.indices 42606=k*k
  words : s.indices 42607=2*k*k
  realZero : s.registers 0=0

structure PivotInvariant (k source arena j : ℕ) (epsilon : ℂ)
    (initial current : MachineState) : Prop where
  pc : current.pc=23
  cached : Cached k source arena current
  counter : current.indices 42620=j
  bound : j ≤ k
  sign : epsilon=1 ∨ epsilon=-1
  determinant : (sourceMatrix k source initial.memory).det=
    epsilon*(sourceMatrix k arena current.memory).det
  accumulator : (⟨current.registers 2,current.registers 3⟩:ℂ)=
    epsilon*leadingProduct k arena j current.memory
  triangular : PartialUpper j (sourceMatrix k arena current.memory)
  pivots : ∀ i < j,readComplex current.memory arena (i*k+i) ≠ 0
  memory : ∀ x : ℕ,x < arena ∨ arena+2*k*k ≤ x → current.memory x=initial.memory x
  indices : ∀ i : ℕ,42700 ≤ i → current.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → current.registers i=initial.registers i

structure SearchInvariant (k source arena j p : ℕ) (epsilon : ℂ)
    (initial current : MachineState) : Prop where
  pc : current.pc=25
  cached : Cached k source arena current
  pivotCounter : current.indices 42620=j
  searchCounter : current.indices 42621=p
  bounds : j ≤ p ∧ p ≤ k ∧ j < k
  exhausted : ∀ i,j ≤ i → i < p → readComplex current.memory arena (i*k+j)=0
  determinant : (sourceMatrix k source initial.memory).det=
    epsilon*(sourceMatrix k arena current.memory).det
  accumulator : (⟨current.registers 2,current.registers 3⟩:ℂ)=
    epsilon*leadingProduct k arena j current.memory
  triangular : PartialUpper j (sourceMatrix k arena current.memory)

/- At the inner-loop header, beforeRow is a mathematical snapshot taken
after loading A[i,j] and computing its quotient by the nonzero pivot. It is
not a supplied row table, execution, future output or runtime state. -/
structure RowUpdateInvariant (k source arena j i col : ℕ) (factor : ℂ)
    (beforeRow current : MachineState) : Prop where
  pc : current.pc=98
  cached : Cached k source arena current
  pivotCounter : current.indices 42620=j
  rowCounter : current.indices 42622=i
  columnCounter : current.indices 42623=col
  bounds : j < i ∧ i < k ∧ j ≤ col ∧ col ≤ k
  factorReal : current.registers 12=factor.re
  factorImag : current.registers 13=factor.im
  factor_eq : factor=readComplex beforeRow.memory arena (i*k+j)/
    readComplex beforeRow.memory arena (j*k+j)
  pivot_ne_zero : readComplex beforeRow.memory arena (j*k+j) ≠ 0
  normSq : current.registers 10=
    (readComplex beforeRow.memory arena (j*k+j)).re^2+
    (readComplex beforeRow.memory arena (j*k+j)).im^2
  updated : ∀ c < col,readComplex current.memory arena (i*k+c)=
    readComplex beforeRow.memory arena (i*k+c)-factor*readComplex beforeRow.memory arena (j*k+c)
  retained : ∀ c,col ≤ c → c < k → readComplex current.memory arena (i*k+c)=
    readComplex beforeRow.memory arena (i*k+c)
  otherRows : ∀ row < k,row ≠ i → ∀ c < k,readComplex current.memory arena (row*k+c)=
    readComplex beforeRow.memory arena (row*k+c)

end NLAExactPivotDeterminantDraft
