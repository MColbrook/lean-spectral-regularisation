module

/- The raw dense scan already skips a zero coefficient prefix. A suffix
   pointer supplies the exact quotient-by-X^k words as a mathematical view;
   no copying, division oracle or new RAM operation is introduced. -/
public import SpectralRegularisation.Implementation.CoefficientHullMemoryWork
public import SpectralRegularisation.Implementation.HullIndexShiftWork

@[expose] public section

noncomputable section
namespace NLACoefficientSupportShift
open Polynomial NLAHullWordStack NLAHullCoefficientStream NLACoefficientHullMemory NLAHullIndexShift

theorem squareWord_shift (memory : ℕ → ℝ) (base k i : ℕ) :
    squareWord memory base (k+i) = squareWord memory (base+2*k) i := by
  simp only [squareWord,show base+2*(k+i) = (base+2*k)+2*i by omega]

theorem coefficientVertex_shift (memory : ℕ → ℝ) (base k i : ℕ) :
    coefficientVertex memory base (k+i) = shift k (coefficientVertex memory (base+2*k) i) := by
  simp [coefficientVertex,shift,squareWord_shift]

theorem supportVertices_shift (memory : ℕ → ℝ) (base k start count : ℕ) :
    supportVertices memory base (k+start) count =
      (supportVertices memory (base+2*k) start count).map (shift k) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    conv_lhs => rw [supportVertices]
    conv_rhs => rw [supportVertices]
    rw [squareWord_shift]
    by_cases h : 0 < squareWord memory (base+2*k) start
    · simp only [if_pos h,List.map_cons,coefficientVertex_shift]
      rw [show k+start+1 = k+(start+1) by omega,ih]
    · simp only [if_neg h]
      rw [show k+start+1 = k+(start+1) by omega,ih]

theorem supportVertices_skip_zeros (memory : ℕ → ℝ) (base start zeros count : ℕ)
    (hZeros : ∀ i < zeros, squareWord memory base (start+i) = 0) :
    supportVertices memory base start (zeros+count) = supportVertices memory base (start+zeros) count := by
  induction zeros generalizing start with
  | zero => simp
  | succ zeros ih =>
    have hZero : squareWord memory base start = 0 := by simpa using hZeros 0 (by omega)
    rw [show (zeros+1)+count = (zeros+count)+1 by omega,supportVertices,
      if_neg (by rw [hZero];exact lt_irrefl 0)]
    have hTail : ∀ i < zeros, squareWord memory base ((start+1)+i) = 0 := by
      intro i hi
      simpa only [show start+1+i = start+(i+1) by omega] using hZeros (i+1) (by omega)
    simpa only [show start+1+zeros = start+(zeros+1) by omega] using ih (start+1) hTail

theorem coefficientWords_suffix (q : ℂ[X]) (memory : ℕ → ℝ) (base k count : ℕ)
    (hWords : CoefficientWords (Polynomial.X^k*q) memory base (k+count)) :
    CoefficientWords q memory (base+2*k) count := by
  intro i hi
  have h := hWords (k+i) (by omega)
  have hCoeff : (Polynomial.X^k*q).coeff (k+i) = q.coeff i := by
    simpa only [Nat.add_comm] using Polynomial.coeff_X_pow_mul q k i
  rw [hCoeff] at h
  simpa only [show base+2*(k+i) = (base+2*k)+2*i by omega] using h

theorem supportVertices_zero_prefix (q : ℂ[X]) (memory : ℕ → ℝ) (base k count : ℕ)
    (hWords : CoefficientWords (Polynomial.X^k*q) memory base (k+count)) :
    ∀ i < k, squareWord memory base i = 0 := by
  intro i hi
  have hCoeff : (Polynomial.X^k*q).coeff i = 0 := by
    rw [Polynomial.coeff_X_pow_mul',if_neg (by omega)]
  rw [squareWord_of_coefficients _ memory base (k+count) i hWords (by omega),hCoeff]
  simp

theorem supportVertices_polynomial_shift (q : ℂ[X]) (memory : ℕ → ℝ) (base k count : ℕ)
    (hWords : CoefficientWords (Polynomial.X^k*q) memory base (k+count)) :
    supportVertices memory base 0 (k+count) =
      (supportVertices memory (base+2*k) 0 count).map (shift k) := by
  have hZeros : ∀ i < k, squareWord memory base (0+i) = 0 := by
    simpa only [Nat.zero_add] using supportVertices_zero_prefix q memory base k count hWords
  rw [supportVertices_skip_zeros memory base 0 k count hZeros,Nat.zero_add]
  simpa only [Nat.add_zero] using supportVertices_shift memory base k 0 count

theorem map_log_shift (k : ℕ) (vertices : List WordVertex) :
    (vertices.map (shift k)).map toLogVertex = (vertices.map toLogVertex).map (shift k) := by
  simp only [List.map_map]
  congr 1

theorem scanned_hull_shift (q : ℂ[X]) (memory : ℕ → ℝ) (base k count : ℕ)
    (hWords : CoefficientWords (Polynomial.X^k*q) memory base (k+count))
    (hDegree : q.natDegree < count) (hq0 : q.coeff 0 ≠ 0) :
    (scanWords (supportVertices memory base 0 (k+count)) []).map toLogVertex =
      (NLACoefficientHull.coefficientHull q).map (shift k) := by
  have hScan := scanWords_shift k (supportVertices memory (base+2*k) 0 count) []
  simp only [List.map_nil] at hScan
  rw [supportVertices_polynomial_shift q memory base k count hWords,hScan,map_log_shift,
    scanned_hull_eq q memory (base+2*k) count (coefficientWords_suffix q memory base k count hWords) hDegree hq0]

end NLACoefficientSupportShift
end
