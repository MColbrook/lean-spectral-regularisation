module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointLayoutWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointMemory
open Matrix DeterministicSpectralRegularisation NLAPolynomialMatrixPointLayout

theorem square_word_bounds (base k : ℕ) (i j : Fin k) :
    base ≤ base+2*(k*i.val+j.val) ∧
      base+2*(k*i.val+j.val)+1<base+2*k*k := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · omega
  · nlinarith

theorem readMatrix_congr (source target : ℕ → ℝ) (base k : ℕ)
    (hSame : ∀ z, base ≤ z → z<base+2*k*k → target z=source z) :
    NLAMatrixMemoryRefinement.readMatrix target base k=
      NLAMatrixMemoryRefinement.readMatrix source base k := by
  ext i j
  have h := square_word_bounds base k i j
  apply Complex.ext <;> simp only [NLAMatrixMemoryRefinement.readMatrix,NLAMatrixBlockGather.complexWord]
  · exact hSame _ h.1 (by omega)
  · exact hSame _ (by omega) h.2

theorem point_word_bounds (base k m t : ℕ) (ht : t<m) (i j : Fin k) :
    base+2*((i.val*k+j.val)*m+t)+1<valuesEnd base k m := by
  have hIndex : i.val*k+j.val<k*k := by
    have hi := i.isLt
    have hj := j.isLt
    nlinarith
  have h := Nat.mul_le_mul_right m (show i.val*k+j.val+1 ≤ k*k by omega)
  dsimp only [valuesEnd]
  nlinarith

theorem pointMatrix_congr (source target : ℕ → ℝ) (base k m t bound : ℕ)
    (ht : t<m) (hEnd : valuesEnd base k m ≤ bound)
    (hSame : ∀ z, z<bound → target z=source z) :
    pointMatrix target base k m t=pointMatrix source base k m t := by
  ext i j
  have h := point_word_bounds base k m t ht i j
  apply Complex.ext <;> simp only [pointMatrix,NLAToomStridedGather.complexWord]
  · exact hSame _ (by omega)
  · exact hSame _ (by omega)

theorem temporaryA_le_arena (output k m : ℕ) : temporaryA output k m ≤ arena output k m := by
  dsimp only [arena,temporaryB]
  omega

theorem squares_before_endAddress (q R output k m : ℕ) :
    temporaryA output k m+2*(k*k) ≤ endAddress q R output k m ∧
      temporaryB output k m+2*(k*k) ≤ endAddress q R output k m := by
  dsimp only [endAddress,arena,temporaryB]
  simp only [Nat.mul_assoc]
  constructor <;> omega

theorem point_before_next (output k r t : ℕ) (hr : r<t) :
    pointBase output k r+2*k*k ≤ pointBase output k t := by
  have h := Nat.mul_le_mul_left (2*(k*k)) (show r+1 ≤ t by omega)
  dsimp only [pointBase]
  nlinarith

theorem point_before_output_end (output k m t : ℕ) (ht : t<m) :
    pointBase output k t+2*k*k ≤ valuesEnd output k m := by
  have h := Nat.mul_le_mul_left (2*(k*k)) (show t+1 ≤ m by omega)
  dsimp only [pointBase,valuesEnd]
  nlinarith

end NLAPolynomialMatrixPointMemory
