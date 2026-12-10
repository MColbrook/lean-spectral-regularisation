module

public import SpectralRegularisation.Implementation.QuotientFFTStageCachedWork
public import SpectralRegularisation.Implementation.RootQuotientFFTSignedRotationWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageGeometry
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLARootQuotientFFTSignedRotation

def bufferWords (D M g : ℕ) : ℕ := (2*g*M)*(2*D)

theorem vector_indices (M g t j : ℕ) (ht : t < g) (hj : j < M) :
    t*M+j < 2*g*M ∧ (t+g)*M+j < 2*g*M ∧
      t*(2*M)+j < 2*g*M ∧ t*(2*M)+j+M < 2*g*M := by
  have h1:=Nat.mul_le_mul_right M (Nat.succ_le_of_lt ht)
  have h2:=Nat.mul_le_mul_right (2*M) (Nat.succ_le_of_lt ht)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem vector_span (D count base q : ℕ) (hq : q < count) :
    base+q*(2*D)+2*D ≤ base+count*(2*D) := by
  have hm:=Nat.mul_le_mul_right (2*D) (Nat.succ_le_of_lt hq)
  nlinarith only [hm]

theorem separated_vectors (D count source output a b : ℕ) (ha : a < count) (hb : b < count)
    (h : source+count*(2*D) ≤ output ∨ output+count*(2*D) ≤ source) :
    (output+b*(2*D))+2*D ≤ source+a*(2*D) ∨
      (source+a*(2*D))+2*D ≤ output+b*(2*D) := by
  have hs:=vector_span D count source a ha
  have ho:=vector_span D count output b hb
  rcases h with h|h
  · right;omega
  · left;omega

theorem separated_destinations (D M output q : ℕ) (hM : 0 < M) :
    output+q*(2*D)+2*D ≤ output+(q+M)*(2*D) := by
  have hm:=Nat.mul_le_mul_right (2*D) hM
  nlinarith only [hm]

theorem complex_vector_address (memory : ℕ → ℝ) (base D q i : ℕ) :
    readComplex memory (base+q*(2*D)) i=readComplex memory base (q*D+i) := by
  apply Complex.ext
  · change memory (base+q*(2*D)+2*i)=memory (base+2*(q*D+i))
    congr 1
    ring
  · change memory (base+q*(2*D)+2*i+1)=memory (base+2*(q*D+i)+1)
    congr 1
    ring

theorem read_source_kept (D count source output : ℕ) (before after : ℕ → ℝ)
    (hsep : source+count*(2*D) ≤ output ∨ output+count*(2*D) ≤ source)
    (hframe : ∀x,x < output ∨ output+count*(2*D) ≤ x → after x=before x)
    (q i : ℕ) (hq : q < count) (hi : i < D) :
    readComplex after source (q*D+i)=readComplex before source (q*D+i) := by
  have hs:=vector_span D count source q hq
  have hword (e : ℕ) (he : e < 2) :
      after (source+2*(q*D+i)+e)=before (source+2*(q*D+i)+e) := by
    apply hframe
    rcases hsep with h|h
    · left
      nlinarith
    · right
      omega
  apply Complex.ext
  · exact hword 0 (by decide)
  · exact hword 1 (by decide)

theorem vector_word_outside (D base q r i e : ℕ) (hq : q≠r) (hi : i < D) (he : e < 2) :
    base+q*(2*D)+2*i+e < base+r*(2*D) ∨
      base+r*(2*D)+2*D ≤ base+q*(2*D)+2*i+e := by
  rcases lt_or_gt_of_ne hq with hqr|hrq
  · have hm:=Nat.mul_le_mul_right (2*D) (Nat.succ_le_of_lt hqr)
    left
    nlinarith
  · have hm:=Nat.mul_le_mul_right (2*D) (Nat.succ_le_of_lt hrq)
    right
    nlinarith

theorem read_other_vector (D base q r : ℕ) (before after : ℕ → ℝ) (hq : q≠r)
    (hframe : ∀x,x < base+r*(2*D) ∨ base+r*(2*D)+2*D ≤ x → after x=before x)
    (i : ℕ) (hi : i < D) :
    readComplex after base (q*D+i)=readComplex before base (q*D+i) := by
  have hword (e : ℕ) (he : e < 2) :
      after (base+2*(q*D+i)+e)=before (base+2*(q*D+i)+e) := by
    apply hframe
    convert vector_word_outside D base q r i e hq hi he using 1 <;> ring
  apply Complex.ext
  · exact hword 0 (by decide)
  · exact hword 1 (by decide)

theorem rotate_ext (D shift : ℕ) (a b : ℕ → ℂ) (hs : shift ≤ D)
    (h : ∀i,i < D → a i=b i) (j : ℕ) (hj : j < D) :
    rotate D shift a j=rotate D shift b j := by
  have hi:=source_index_lt D shift j hs hj
  unfold rotate at *
  split_ifs at hi ⊢ <;> rw [h _ hi]

end NLAQuotientFFTStageGeometry
