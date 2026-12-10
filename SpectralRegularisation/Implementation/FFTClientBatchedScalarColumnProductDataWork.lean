module

/- Attributed source port of BatchedScalarColumnProductDataWork; original pinned source SHA256 a9c6e6bda04c61ad6bf3f0d6b0bb836aebc8a8b4fdbf4736866e0dce82913755. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCorrectCallerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Ordinary polynomial row-by-column products using the existing actual
grid with square order ONE. Applications use rows=1 or inner=1, so this
does not square-pad a thin width to the coefficient count. Old grid and
coefficient-product proofs are imported with zero repeated proof credit. -/
noncomputable section
namespace NLAFFTClientBatchedScalarColumnProductData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientPolynomialCoefficientArrayView
open scoped BigOperators

structure Layout where
  rows : ℕ
  inner : ℕ
  count : ℕ
  keep : ℕ
  left : ℕ
  right : ℕ
  output : ℕ
  arena : ℕ

def gridLayout (L : Layout) : NLAFFTClientPolynomialTallSkinnyData.Layout :=
  {order:=1,rows:=L.rows,inner:=L.inner,cols:=1,inputCount:=L.count,keep:=L.keep,
    left:=L.left,right:=L.right,output:=L.output,arena:=L.arena}

structure Inputs (L : Layout) (s : MachineState) : Prop where
  rows_eq : s.indices 0=L.rows
  inner_eq : s.indices 1=L.inner
  count_eq : s.indices 2=L.count
  keep_eq : s.indices 3=L.keep
  left_eq : s.indices 15=L.left
  right_eq : s.indices 16=L.right
  output_eq : s.indices 17=L.output
  arena_eq : s.indices 18=L.arena

def productPolynomial (L : Layout) (memory : ℕ → ℝ) (row : ℕ) : Polynomial ℂ :=
  ∑ k∈Finset.range L.inner,rowPolynomial memory L.left L.count (row*L.inner+k)*
    rowPolynomial memory L.right L.count k

def assignments : List Assignment := [
  .literal 28309 0,.add 28300 0 28309,.add 28301 1 28309,
  .add 28302 2 28309,.add 28303 3 28309,
  .literal 0 1,.add 1 28300 28309,.add 2 28301 28309,.literal 3 1,
  .add 4 28302 28309,.add 5 28303 28309]

theorem assignment_length : assignments.length=11 := by decide

theorem grid_inputs (L : Layout) (s : MachineState) (h : Inputs L s) :
    NLAFFTClientPolynomialTallSkinnyData.Inputs (gridLayout L) (run assignments s) := by
  constructor <;> simp [assignments,run,applyAssignment,destination,value,gridLayout,
    h.rows_eq,h.inner_eq,h.count_eq,h.keep_eq,h.left_eq,h.right_eq,h.output_eq,h.arena_eq]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 28310 ≤ i) :
    (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈assignments,destination a<28310 := by simp [assignments,destination]
  have hd:=h a ha
  omega

theorem product_view (L : Layout) (memory : ℕ → ℝ) (row : ℕ) :
    NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial (gridLayout L) memory row 0=
      productPolynomial L memory row := by
  simp only [NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial,
    NLAFFTClientPolynomialTallSkinnyAlgebra.leftPolynomial,NLAFFTClientPolynomialTallSkinnyAlgebra.rightPolynomial,
    gridLayout,productPolynomial,Nat.mul_one,Nat.add_zero]

end NLAFFTClientBatchedScalarColumnProductData
