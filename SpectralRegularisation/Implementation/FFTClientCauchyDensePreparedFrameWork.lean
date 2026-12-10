module

/- Attributed source port of CauchyDensePreparedFrameWork; original pinned source SHA256 2716ebc651580302432321f75664086560abd2d6b57c514f8dbf50230554616a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseCanonicalDataWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseWordFrameWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderProductSourceWork

@[expose] public section

namespace NLAFFTClientCauchyDensePreparedFrame
open NLAPolynomialDegree NLAFFTClientCauchyDenseWordFrame NLAFFTClientCauchyDenseCanonicalData

theorem prefix_of_output_frame (s t : ℕ → ℝ) (output words arena last : ℕ)
 (h : ∀ x,(x<output ∨ output+words ≤ x) → (x<arena ∨ last ≤ x) → t x=s x)
 (hArena : output ≤ arena) : ∀ x,x<output → t x=s x := by
 intro x hx
 exact h x (Or.inl hx) (Or.inl (hx.trans_le hArena))

theorem prefix_restrict (s t : ℕ → ℝ) (first last : ℕ)
 (h : ∀ x,x<last → t x=s x) (he : first ≤ last) : ∀ x,x<first → t x=s x := by
 intro x hx
 exact h x (hx.trans_le he)

theorem finite_nodes (s t : ℕ → ℝ) (limit nodes n : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : nodes+2*n ≤ limit) :
 (fun i : Fin n=>readComplex t nodes i.val)=(fun i : Fin n=>readComplex s nodes i.val) := by
 funext i
 apply before_word s t limit nodes i.val h
 have hi:=i.isLt
 omega

theorem nodes_injective (s t : ℕ → ℝ) (limit nodes n : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : nodes+2*n ≤ limit)
 (hNodes : Set.InjOn (readComplex s nodes) (↑(Finset.range n))) :
 Set.InjOn (readComplex t nodes) (↑(Finset.range n)) := by
 intro i hi j hj hij
 have hI : i<n := by simpa only [Finset.mem_coe,Finset.mem_range] using hi
 have hJ : j<n := by simpa only [Finset.mem_coe,Finset.mem_range] using hj
 have ei:=before_word s t limit nodes i h (by omega)
 have ej:=before_word s t limit nodes j h (by omega)
 exact hNodes hi hj (ei.symm.trans (hij.trans ej))

theorem raw_matrix (s t : ℕ → ℝ) (limit source rows cols : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : source+2*(rows*cols) ≤ limit) :
 rawMatrix t source rows cols=rawMatrix s source rows cols := by
 funext i j
 apply before_word s t limit source (i.val*cols+j.val) h
 have hm:=Nat.mul_le_mul_right cols (Nat.succ_le_iff.mpr i.isLt)
 have hj:=j.isLt
 nlinarith

theorem left_matrix (s t : ℕ → ℝ) (limit source n w : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : source+2*(n*w) ≤ limit) :
 leftMatrix t source n w=leftMatrix s source n w := by
 funext i l
 apply before_word s t limit source (l.val*n+i.val) h
 have hm:=Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr l.isLt)
 have hi:=i.isLt
 nlinarith

theorem right_matrix (s t : ℕ → ℝ) (limit source w n : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : source+2*(w*n) ≤ limit) :
 rightMatrix t source w n=rightMatrix s source w n :=
 raw_matrix s t limit source w n h he

theorem rhs_matrix (s t : ℕ → ℝ) (limit source n r : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : source+2*(n*r) ≤ limit) :
 rhsMatrix t source n r=rhsMatrix s source n r :=
 left_matrix s t limit source n r h he

theorem row_polynomial (s t : ℕ → ℝ) (limit source rows count row : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : source+2*(rows*count) ≤ limit) (hr : row<rows) :
 NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial t source count row=
 NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial s source count row :=
 NLAFFTClientPolynomialArrayViewFrame.row_prefix s t source rows count row limit h he hr

theorem point_product (s t : ℕ → ℝ) (limit nodes n : ℕ)
 (h : ∀ x,x<limit → t x=s x) (he : nodes+2*n ≤ limit) :
 NLAPolynomialProductTreeProduct.pointProduct n (readComplex t nodes)=
 NLAPolynomialProductTreeProduct.pointProduct n (readComplex s nodes) := by
 rw [←node_polynomial_eq_tree,←node_polynomial_eq_tree,finite_nodes s t limit nodes n h he]

end NLAFFTClientCauchyDensePreparedFrame
