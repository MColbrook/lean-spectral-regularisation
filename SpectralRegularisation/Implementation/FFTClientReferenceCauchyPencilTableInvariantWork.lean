module

/- Attributed higher-client port of ReferenceCauchyPencilTableInvariantWork; original
guarded source SHA256 c8becd06b06204a1dbe1c8d82c35684225c8d2585bc8e874fe6359726570290f.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableTransitionsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableData NLAFFTClientReferenceCauchyPencilTableMemory

def value (n k lambda left right row column node : ℕ) (memory : ℕ→ℝ) : ℂ :=
  NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex memory lambda)
    (fun i=>readComplex memory left (row*n+i)) (fun i=>readComplex memory right (i*k+column))
    (NLAScalarCauchyExternalNodes.point (samples n) node)

structure Invariant (radix n k lambda left right B rank : ℕ) (original s : MachineState) : Prop where
  cache : Cached n k lambda left right B s
  frontier : s.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  completed : ∀ row,row<k → ∀ column,column<k → row*k+column<rank → ∀ j,j<samples n →
    readComplex s.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      value n k lambda left right row column j original.memory
  denominators : ∀ j,j<samples n → readComplex s.memory (p0Base n k B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex original.memory lambda)).eval
      (NLAScalarCauchyExternalNodes.point (samples n) j)
  memory : ∀ x,x<B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x →
    s.memory x=original.memory x
  indices : ∀ i,43900 ≤ i → s.indices i=original.indices i
  reals : ∀ i,32 ≤ i → s.registers i=original.registers i

theorem pc_transfer (radix n k lambda left right B rank pc : ℕ) (original s : MachineState)
    (h : Invariant radix n k lambda left right B rank original s) :
    Invariant radix n k lambda left right B rank original {s with pc:=pc} := by
  exact ⟨NLAFFTClientReferenceCauchyPencilTableTransitions.cached_pc n k lambda left right B pc s h.cache,
    h.frontier,h.completed,h.denominators,h.memory,h.indices,h.reals⟩

theorem state_transfer (radix n k lambda left right B rank : ℕ) (original s t : MachineState)
    (h : Invariant radix n k lambda left right B rank original s)
    (hc : Cached n k lambda left right B t) (hm : t.memory=s.memory)
    (hf : t.indices 17=s.indices 17) (hi : ∀ i,43900 ≤ i → t.indices i=s.indices i)
    (hr : ∀ i,32 ≤ i → t.registers i=s.registers i) :
    Invariant radix n k lambda left right B rank original t := by
  refine ⟨hc,hf.trans h.frontier,?_,?_,?_,?_,?_⟩
  · simpa only [hm] using h.completed
  · simpa only [hm] using h.denominators
  · intro x hx;exact (congrFun hm x).trans (h.memory x hx)
  · intro i hh;exact (hi i hh).trans (h.indices i hh)
  · intro i hh;exact (hr i hh).trans (h.reals i hh)

theorem pair_unique (k row column r c : ℕ) (hr : row<k) (hc : column<k)
    (hR : r<k) (hC : c<k) (he : row*k+column=r*k+c) : row=r ∧ column=c := by
  have hrow : row=r := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have hm:=Nat.mul_le_mul_right k (show row+1≤r by omega)
      nlinarith
    · have hm:=Nat.mul_le_mul_right k (show r+1≤row by omega)
      nlinarith
  subst r
  exact ⟨rfl,by omega⟩

theorem source_complex (radix n k lambda left right B rank base index : ℕ)
    (original s : MachineState) (h : Invariant radix n k lambda left right B rank original s)
    (he : base+2*(index+1)≤B) : readComplex s.memory base index=readComplex original.memory base index :=
  NLAFFTClientReferenceCauchyPencilScalarEntry.complex_low_frame original.memory s.memory base index B
    (fun x hx=>h.memory x (Or.inl hx)) he

theorem left_index_end (n k row i left B : ℕ) (hr : row<k) (hi : i<n)
    (he : left+2*k*n≤B) : left+2*(row*n+i+1)≤B := by
  have hm:=Nat.mul_le_mul_right n (show row+1≤k by omega)
  nlinarith

theorem value_transfer (radix n k lambda left right B rank row column j : ℕ)
    (original s : MachineState) (h : Invariant radix n k lambda left right B rank original s)
    (hr : row<k) (hc : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B) :
    value n k lambda left right row column j s.memory=value n k lambda left right row column j original.memory := by
  apply NLAFFTClientReferenceCauchyPencilScalarEntry.cauchySum_congr n
  · intro i hi;exact source_complex radix n k lambda left right B rank lambda i original s h (by omega)
  · intro i hi;exact source_complex radix n k lambda left right B rank left (row*n+i) original s h
      (left_index_end n k row i left B hr hi hLeft)
  · intro i hi;exact source_complex radix n k lambda left right B rank right (i*k+column) original s h
      (NLAFFTClientReferenceCauchyPencilScalarEntry.right_index_end n k column i right B hi hc hRight)

end NLAFFTClientReferenceCauchyPencilTableInvariant
