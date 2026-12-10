module

/- Attributed source port of BatchedPolynomialJoinContentWork; original pinned source SHA256 e584c4cc6dbffa25ad57a9bf05f04cbf799f837666885a6f6f23e3dd1880820f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinGeometryWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinContent
open NLABatchedPolynomialJoinData NLAFFTClientBatchedPolynomialJoinAlgebra NLAFFTClientBatchedPolynomialJoinGeometry

def expected (L : Layout) (initial : ℕ → ℝ) (row done col k : ℕ) : ℂ :=
  outputValue L initial col k+accumulated L initial row col k+
    if col<done then contribution L initial row col k else 0

def Content (L : Layout) (initial memory : ℕ → ℝ) (row done : ℕ) : Prop :=
  ∀ col<L.cols, ∀ k<L.outputCount, outputValue L memory col k=expected L initial row done col k

def OuterContent (L : Layout) (initial memory : ℕ → ℝ) (row : ℕ) : Prop :=
  ∀ col<L.cols, ∀ k<L.outputCount,
    outputValue L memory col k=outputValue L initial col k+accumulated L initial row col k

theorem expected_succ_current (L : Layout) (initial : ℕ → ℝ) (row col k : ℕ) :
    expected L initial row (col+1) col k=
      expected L initial row col col k+contribution L initial row col k := by
  simp only [expected,if_pos (Nat.lt_succ_self col),if_neg (Nat.lt_irrefl col),add_zero]

theorem expected_succ_other (L : Layout) (initial : ℕ → ℝ) (row done col k : ℕ) (h : col≠done) :
    expected L initial row (done+1) col k=expected L initial row done col k := by
  have he : (col<done+1) ↔ col<done := by omega
  simp only [expected,he]

theorem outer_zero (L : Layout) (initial : ℕ → ℝ) : OuterContent L initial initial 0 := by
  intro col hc k hk
  simp only [accumulated_zero,add_zero]

theorem outer_to_inner (L : Layout) (initial memory : ℕ → ℝ) (row : ℕ)
    (h : OuterContent L initial memory row) : Content L initial memory row 0 := by
  intro col hc k hk
  simpa only [expected,if_neg (Nat.not_lt_zero col),add_zero] using h col hc k hk

theorem inner_to_outer (L : Layout) (initial memory : ℕ → ℝ) (row : ℕ)
    (h : Content L initial memory row L.cols) : OuterContent L initial memory (row+1) := by
  intro col hc k hk
  simpa only [expected,if_pos hc,accumulated_succ,add_assoc] using h col hc k hk

theorem contribution_prefix (L : Layout) (initial memory : ℕ → ℝ) (row col k : ℕ)
    (hr : row<L.rows) (hc : col<L.cols)
    (hPrefix : ∀ z, z<L.output → memory z=initial z)
    (hBefore : L.source+inputWords L ≤ L.output) :
    contribution L memory row col k=contribution L initial row col k := by
  have hRows:=Nat.mul_le_mul_right L.cols (show row+1≤L.rows by omega)
  have hEntry : row*L.cols+col<L.rows*L.cols := by nlinarith only [hRows,hc]
  have hSpan : L.source+2*((L.rows*L.cols)*L.inputCount)≤L.output := by
    simpa only [inputWords,inputCoefficients,inputCells] using hBefore
  have hPolynomial : sourcePolynomial L memory row col=sourcePolynomial L initial row col :=
    NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.source (L.rows*L.cols)
      L.inputCount (row*L.cols+col) L.output hPrefix hSpan hEntry
  rw [←contribution_coefficient,hPolynomial,contribution_coefficient]

theorem content_step (L : Layout) (initial before memory : ℕ → ℝ) (row current : ℕ)
    (hr : row<L.rows) (hc : current<L.cols) (hContent : Content L initial before row current)
    (hPrefix : ∀ z, z<L.output → before z=initial z) (hBefore : L.source+inputWords L≤L.output)
    (hWords : ∀ i<addCount L row,
      NLAToomWeightedAccumulate.complexWord memory (destinationPointer L row current) i=
        NLAToomWeightedAccumulate.complexWord before (destinationPointer L row current) i+
        NLAToomWeightedAccumulate.complexWord before (sourcePointer L row current) i)
    (hFrame : ∀ z, z<destinationPointer L row current ∨
      destinationPointer L row current+2*addCount L row≤z → memory z=before z) :
    Content L initial memory row (current+1) := by
  intro col hcol k hk
  by_cases hSame : col=current
  · subst col
    by_cases hActive : offset L row≤k ∧ k-offset L row<L.inputCount
    · have hi:=(clipped_active L row k hk).mp hActive
      have hResult:=hWords (k-offset L row) hi.2
      rw [destination_read L memory row current k hi.1,destination_read L before row current k hi.1,
        source_read] at hResult
      have hContribution : NLAPolynomialDegree.readComplex before L.source
          ((row*L.cols+current)*L.inputCount+(k-offset L row))=contribution L before row current k := by
        simp only [contribution,if_pos hActive]
      rw [hContribution,contribution_prefix L initial before row current k hr hc hPrefix hBefore,
        hContent current hc k hk] at hResult
      rw [expected_succ_current]
      exact hResult
    · have hInactive : ¬(offset L row≤k ∧ k-offset L row<addCount L row) := by
        exact fun h => hActive ((clipped_active L row k hk).mpr h)
      have hUnchanged:=output_outside_written L before memory row current current k hk (Or.inr hInactive) hFrame
      have hZero : contribution L initial row current k=0 := by simp only [contribution,if_neg hActive]
      rw [expected_succ_current,hZero,add_zero]
      exact hUnchanged.trans (hContent current hc k hk)
  · have hUnchanged:=output_outside_written L before memory row current col k hk (Or.inl hSame) hFrame
    rw [expected_succ_other L initial row current col k hSame]
    exact hUnchanged.trans (hContent col hcol k hk)

end NLAFFTClientBatchedPolynomialJoinContent

