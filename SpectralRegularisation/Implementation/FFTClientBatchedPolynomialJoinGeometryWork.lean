module

/- Attributed source port of BatchedPolynomialJoinGeometryWork; original pinned source SHA256 dd84d5be28fa8ce88c469fb91f0108081450958cbd5981dac9cc2e625fcd7124. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinGeometry
open NLABatchedPolynomialJoinData

def outputValue (L : Layout) (memory : ℕ → ℝ) (col k : ℕ) : ℂ :=
  NLAPolynomialDegree.readComplex memory L.output (col*L.outputCount+k)

theorem word_outside_written (L : Layout) (row current col k bit : ℕ)
    (hk : k<L.outputCount) (hb : bit<2)
    (hOutside : col≠current ∨ ¬(offset L row≤k ∧ k-offset L row<addCount L row)) :
    L.output+2*(col*L.outputCount+k)+bit < destinationPointer L row current ∨
      destinationPointer L row current+2*addCount L row ≤ L.output+2*(col*L.outputCount+k)+bit := by
  by_cases hZero : addCount L row=0
  · omega
  have hCount:=(count_bounds L row).2
  have hTotal : offset L row+addCount L row ≤ L.outputCount := by omega
  dsimp only [destinationPointer]
  rcases hOutside with hCol|hOffset
  · by_cases hLess : col<current
    · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1≤current by omega)
      left
      nlinarith only [hm,hk,hb,Nat.zero_le (offset L row)]
    · have hm:=Nat.mul_le_mul_right L.outputCount (show current+1≤col by omega)
      right
      nlinarith only [hm,hTotal,Nat.zero_le k,Nat.zero_le bit]
  · by_cases hCol : col=current
    · subst col
      by_cases hLess : k<offset L row
      · left
        omega
      · have hAfter : offset L row+addCount L row≤k := by omega
        right
        omega
    · by_cases hLess : col<current
      · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1≤current by omega)
        left
        nlinarith only [hm,hk,hb,Nat.zero_le (offset L row)]
      · have hm:=Nat.mul_le_mul_right L.outputCount (show current+1≤col by omega)
        right
        nlinarith only [hm,hTotal,Nat.zero_le k,Nat.zero_le bit]

theorem output_outside_written (L : Layout) (initial memory : ℕ → ℝ)
    (row current col k : ℕ) (hk : k<L.outputCount)
    (hOutside : col≠current ∨ ¬(offset L row≤k ∧ k-offset L row<addCount L row))
    (hFrame : ∀ z, z<destinationPointer L row current ∨
      destinationPointer L row current+2*addCount L row≤z → memory z=initial z) :
    outputValue L memory col k=outputValue L initial col k := by
  apply Complex.ext
  · exact hFrame _ (word_outside_written L row current col k 0 hk (by decide) hOutside)
  · exact hFrame _ (word_outside_written L row current col k 1 hk (by decide) hOutside)

theorem destination_read (L : Layout) (memory : ℕ → ℝ) (row col k : ℕ)
    (hOffset : offset L row≤k) :
    NLAToomWeightedAccumulate.complexWord memory (destinationPointer L row col) (k-offset L row)=
      outputValue L memory col k := by
  have hAddr : destinationPointer L row col+2*(k-offset L row)=L.output+2*(col*L.outputCount+k) := by
    dsimp only [destinationPointer]
    omega
  apply Complex.ext <;>
    simp only [NLAToomWeightedAccumulate.complexWord,outputValue,NLAPolynomialDegree.readComplex,hAddr]

theorem source_read (L : Layout) (memory : ℕ → ℝ) (row col i : ℕ) :
    NLAToomWeightedAccumulate.complexWord memory (sourcePointer L row col) i=
      NLAPolynomialDegree.readComplex memory L.source ((row*L.cols+col)*L.inputCount+i) := by
  have hAddr : sourcePointer L row col+2*i=L.source+2*((row*L.cols+col)*L.inputCount+i) := by
    dsimp only [sourcePointer]
    ring
  apply Complex.ext <;>
    simp only [NLAToomWeightedAccumulate.complexWord,NLAPolynomialDegree.readComplex,hAddr]

end NLAFFTClientBatchedPolynomialJoinGeometry

