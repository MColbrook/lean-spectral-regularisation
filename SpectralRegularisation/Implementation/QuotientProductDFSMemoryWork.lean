module

public import SpectralRegularisation.Implementation.QuotientProductDFSCachedWork
public import SpectralRegularisation.Implementation.RootQuotientProductCodecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSMemory
open scoped BigOperators
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductBFSShape NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTBlockPacking NLAQuotientPolynomialPackingInvariant
open NLARootQuotientProductBridge

def inputClasses (h source : ℕ) (memory : ℕ→ℝ) :
    ℕ → AdjoinRoot (modulus ℂ (coefficientDim h)) := fun row =>
 if row<blockCount h then AdjoinRoot.mk (modulus ℂ (coefficientDim h))
   (blockPolynomial (blockWidth h) (readComplex memory source) row) else 0

theorem row_index_lt (L D row i : ℕ) (hr : row<L) (hi : i<D) : row*D+i<L*D := by
 have hb:=Nat.mul_le_mul_right D (Nat.succ_le_of_lt hr)
 have he : (row+1)*D=row*D+D := by ring
 rw [he] at hb
 omega

theorem readComplex_prefix (count source bound : ℕ) (left right : ℕ→ℝ)
    (hs : source+2*count ≤ bound) (hf : ∀x,x<bound → left x=right x)
    (i : ℕ) (hi : i<count) : readComplex left source i=readComplex right source i := by
 apply readComplex_congr_at
 · apply hf
   omega
 · apply hf
   omega

theorem table_class_prefix (L D base row : ℕ) (left right : ℕ→ℝ)
    (hr : row<L) (hf : ∀x,x<base+2*(L*D) → left x=right x) :
    encoded D (fun i=>readComplex left base (row*D+i))=
      encoded D (fun i=>readComplex right base (row*D+i)) := by
 apply encoded_prefix_ext
 intro i hi
 exact readComplex_prefix (L*D) base (base+2*(L*D)) left right (by omega) hf
  (row*D+i) (row_index_lt L D row i hr hi)

theorem inputClasses_congr (h source : ℕ) (left right : ℕ→ℝ)
    (hv : ∀i,i<2^h → readComplex left source i=readComplex right source i) :
    inputClasses h source left=inputClasses h source right := by
 funext row
 by_cases hr : row<blockCount h
 · simp only [inputClasses,if_pos hr]
   apply congrArg (AdjoinRoot.mk (modulus ℂ (coefficientDim h)))
   unfold blockPolynomial prefixPolynomial
   apply Finset.sum_congr rfl
   intro i hi
   have hib : i<blockWidth h:=Finset.mem_range.mp hi
   have hidx:=row_index_lt (blockCount h) (blockWidth h) row i hr hib
   rw [capacity_factorization h] at hidx
   dsimp only
   rw [hv (row*blockWidth h+i) hidx]
 · simp [inputClasses,hr]

theorem inputClasses_of_prefix_frame (h source bound : ℕ) (left right : ℕ→ℝ)
    (hs : source+2*2^h ≤ bound) (hf : ∀x,x<bound → left x=right x) :
    inputClasses h source left=inputClasses h source right := by
 apply inputClasses_congr
 intro i hi
 exact readComplex_prefix (2^h) source bound left right hs hf i hi

end NLAQuotientProductDFSMemory
