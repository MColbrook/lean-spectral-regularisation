module

/- Attributed source port of PolynomialWindowMatrixViewWork; original pinned source SHA256 04fc2bb5a58a77a62f217d4eca9f0ca00062b3ae8311d9c75510053e7793853b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialCoefficientArrayViewWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowCoefficientWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWindowMatrixView
open NLAFFTClientPolynomialCoefficientArrayView

def rectangularLayout (order rows cols count rowStart colStart source output : ℕ) :
    NLABatchedPolynomialWindowData.Layout :=
  {outRows:=order,sourceRows:=rows,sourceCols:=cols,sourceCount:=count,outCount:=count,
    rowStart:=rowStart,colStart:=colStart,rowStride:=cols*count,colStride:=count,
    rowCap:=rows*(cols*count),outCols:=order,shift:=0,source:=source,output:=output}

def paddedPolynomial (memory : ℕ → ℝ) (rows cols count rowStart colStart source i j : ℕ) : Polynomial ℂ :=
  if rowStart+i < rows ∧ colStart+j < cols then
    rowPolynomial memory source count ((rowStart+i)*cols+(colStart+j))
  else 0

theorem padded_degree (memory : ℕ → ℝ) (rows cols count rowStart colStart source i j : ℕ) :
    (paddedPolynomial memory rows cols count rowStart colStart source i j).degree < (count:WithBot ℕ) := by
  unfold paddedPolynomial
  split
  · exact row_degree memory source count _
  · simp

theorem valid_available (order rows cols count rowStart colStart source output i j : ℕ)
    (hValid : rowStart+i < rows ∧ colStart+j < cols) :
    NLABatchedPolynomialWindowData.available
      (rectangularLayout order rows cols count rowStart colStart source output) i=count := by
  have hRows:=Nat.mul_le_mul_right (cols*count) (show rowStart+i+1 ≤ rows by omega)
  have hCols:=Nat.mul_le_mul_right count (show 1 ≤ cols by omega)
  simp only [NLABatchedPolynomialWindowData.available,rectangularLayout]
  apply Nat.min_eq_left
  have hSum : (rowStart+i)*(cols*count)+count ≤ rows*(cols*count) := by nlinarith only [hRows,hCols]
  omega

theorem expected_coefficient_eq (memory : ℕ → ℝ)
    (order rows cols count rowStart colStart source output i j k : ℕ) (hk : k < count) :
    NLABatchedPolynomialWindowCoefficient.expectedCoefficient
      (rectangularLayout order rows cols count rowStart colStart source output) memory i j k=
      (paddedPolynomial memory rows cols count rowStart colStart source i j).coeff k := by
  let L:=rectangularLayout order rows cols count rowStart colStart source output
  by_cases hValid : rowStart+i < rows ∧ colStart+j < cols
  · have hAvail:=valid_available order rows cols count rowStart colStart source output i j hValid
    have hTest : L.rowStart+i < L.sourceRows ∧ L.colStart+j < L.sourceCols ∧
        L.shift ≤ k ∧ k < L.shift+NLABatchedPolynomialWindowData.available L i := by
      rw [hAvail]
      simpa only [L,rectangularLayout,Nat.zero_add] using
        (show rowStart+i < rows ∧ colStart+j < cols ∧ 0 ≤ k ∧ k < count from
          ⟨hValid.1,hValid.2,Nat.zero_le _,hk⟩)
    change NLABatchedPolynomialWindowCoefficient.expectedCoefficient L memory i j k=_
    unfold NLABatchedPolynomialWindowCoefficient.expectedCoefficient paddedPolynomial
    rw [if_pos hTest,if_pos hValid,row_coefficient memory source count _ k hk]
    apply Complex.ext <;>
      simp only [L,rectangularLayout,NLABatchedPolynomialWindowData.sourceCursor,
        NLABatchedPolynomialWindowData.rowBase,NLAPolynomialDegree.readComplex,Nat.sub_zero] <;>
      congr 1 <;> ring
  · have hTest : ¬(L.rowStart+i < L.sourceRows ∧ L.colStart+j < L.sourceCols ∧
        L.shift ≤ k ∧ k < L.shift+NLABatchedPolynomialWindowData.available L i) := by
      intro h
      exact hValid ⟨h.1,h.2.1⟩
    change NLABatchedPolynomialWindowCoefficient.expectedCoefficient L memory i j k=_
    simp only [NLABatchedPolynomialWindowCoefficient.expectedCoefficient,if_neg hTest,
      paddedPolynomial,if_neg hValid,Polynomial.coeff_zero]

theorem gathered_matrix (initial memory : ℕ → ℝ)
    (order rows cols count rowStart colStart source output i j : ℕ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed
      (rectangularLayout order rows cols count rowStart colStart source output)
      memory initial (order*order)) (hi : i < order) (hj : j < order) :
    matrixPolynomial memory output order count i j=
      paddedPolynomial initial rows cols count rowStart colStart source i j := by
  let L:=rectangularLayout order rows cols count rowStart colStart source output
  have hPos : 0 < order := by omega
  have hm:=Nat.mul_le_mul_right order (show i+1 ≤ order by omega)
  have hEntry : i*order+j < order*order := by nlinarith only [hm,hj]
  have hDiv : (i*order+j)/order=i := by
    rw [show i*order+j=order*i+j by ring,Nat.mul_add_div hPos,Nat.div_eq_of_lt hj,Nat.add_zero]
  have hMod : (i*order+j)%order=j := by
    rw [show i*order+j=order*i+j by ring,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  apply Polynomial.ext
  intro k
  by_cases hk : k < count
  · change (rowPolynomial memory output count (i*order+j)).coeff k=_
    rw [row_coefficient memory output count (i*order+j) k hk]
    have hc:=NLABatchedPolynomialWindowCoefficient.completed_coefficient L memory initial
      (order*order) (i*order+j) k hCompleted hEntry hk
    change (⟨memory (NLABatchedPolynomialWindowData.outputCursor L (i*order+j)+2*k),
      memory (NLABatchedPolynomialWindowData.outputCursor L (i*order+j)+(2*k+1))⟩:ℂ)=
      NLABatchedPolynomialWindowCoefficient.expectedCoefficient L initial
        ((i*order+j)/order) ((i*order+j)%order) k at hc
    rw [hDiv,hMod,expected_coefficient_eq initial order rows cols count rowStart colStart source output i j k hk] at hc
    convert hc using 1
    apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex,NLABatchedPolynomialWindowData.outputCursor,L,rectangularLayout] <;>
      congr 1 <;> ring
  · have hCount : (count:WithBot ℕ) ≤ (k:WithBot ℕ) := by exact_mod_cast (Nat.le_of_not_gt hk)
    exact (Polynomial.coeff_eq_zero_of_degree_lt ((row_degree memory output count (i*order+j)).trans_le hCount)).trans
      (Polynomial.coeff_eq_zero_of_degree_lt ((padded_degree initial rows cols count rowStart colStart source i j).trans_le hCount)).symm

end NLAFFTClientPolynomialWindowMatrixView
