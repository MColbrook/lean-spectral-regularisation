module

/- Attributed source port of PolynomialMatrixCoefficientAlgebraWork; original pinned source SHA256 502f867c5456d4e8413ea6b9660d345d8df4fe54630519fa240060c753b4adae. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.PolynomialMatrixPointRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationReconstructWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

/-! Ordinary coefficient-row encodings for the forthcoming composed program.
The algebra connects the executed scalar clients; it asserts no new clock. -/
noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientAlgebra
open Polynomial Matrix

def flatPolynomial (A : ℕ → ℕ → Polynomial ℂ) (k entry : ℕ) : Polynomial ℂ :=
  A (entry/k) (entry%k)

def productPolynomial (A B : ℕ → ℕ → Polynomial ℂ) (k i j : ℕ) : Polynomial ℂ :=
  ∑ t : Fin k, A i t.val*B t.val j

def evalMatrix (A : ℕ → ℕ → Polynomial ℂ) (k : ℕ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => (A i.val j.val).eval z

theorem flatPolynomial_entry (A : ℕ → ℕ → Polynomial ℂ) (k i j : ℕ)
    (hi : i<k) (hj : j<k) : flatPolynomial A k (i*k+j)=A i j := by
  have hk : 0<k := by omega
  rw [flatPolynomial,show i*k+j=k*i+j by ring,Nat.mul_add_div hk,Nat.div_eq_of_lt hj,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem flat_indices (k entry : ℕ) (h : entry<k*k) : entry/k<k ∧ entry%k<k := by
  have hk : 0<k := by nlinarith
  exact ⟨(Nat.div_lt_iff_lt_mul hk).mpr h,Nat.mod_lt _ hk⟩

theorem flat_degree (A : ℕ → ℕ → Polynomial ℂ) (k N entry : ℕ)
    (h : entry<k*k) (hd : ∀ i<k, ∀ j<k, (A i j).degree<(N:WithBot ℕ)) :
    (flatPolynomial A k entry).degree<(N:WithBot ℕ) := by
  obtain ⟨hi,hj⟩ := flat_indices k entry h
  exact hd _ hi _ hj

theorem product_degree (A B : ℕ → ℕ → Polynomial ℂ) (k N i j : ℕ)
    (hi : i<k) (hj : j<k)
    (hA : ∀ a<k, ∀ b<k, (A a b).degree<(N:WithBot ℕ))
    (hB : ∀ a<k, ∀ b<k, (B a b).degree<(N:WithBot ℕ)) :
    (productPolynomial A B k i j).degree<((2*N+1:ℕ):WithBot ℕ) := by
  have hTerm (t : Fin k) : (A i t.val*B t.val j).degree ≤ ((2*N:ℕ):WithBot ℕ) := by
    calc
      _ ≤ (A i t.val).degree+(B t.val j).degree := degree_mul_le _ _
      _ ≤ (N:WithBot ℕ)+(N:WithBot ℕ) := add_le_add (hA i hi t t.isLt).le (hB t t.isLt j hj).le
      _ = ((2*N:ℕ):WithBot ℕ) := by simp [two_mul]
  calc
    _ ≤ (Finset.univ : Finset (Fin k)).sup (fun t => (A i t.val*B t.val j).degree) := degree_sum_le _ _
    _ ≤ ((2*N:ℕ):WithBot ℕ) := Finset.sup_le (fun t ht => hTerm t)
    _ < ((2*N+1:ℕ):WithBot ℕ) := by exact_mod_cast (show 2*N<2*N+1 by omega)

theorem flat_product_degree (A B : ℕ → ℕ → Polynomial ℂ) (k N entry : ℕ)
    (h : entry<k*k)
    (hA : ∀ a<k, ∀ b<k, (A a b).degree<(N:WithBot ℕ))
    (hB : ∀ a<k, ∀ b<k, (B a b).degree<(N:WithBot ℕ)) :
    (flatPolynomial (productPolynomial A B k) k entry).degree<((2*N+1:ℕ):WithBot ℕ) := by
  obtain ⟨hi,hj⟩ := flat_indices k entry h
  exact product_degree A B k N _ _ hi hj hA hB

theorem product_eval (A B : ℕ → ℕ → Polynomial ℂ) (k : ℕ) (i j : Fin k) (z : ℂ) :
    (productPolynomial A B k i.val j.val).eval z=(evalMatrix A k z*evalMatrix B k z) i j := by
  change (evalRingHom z) (∑ t : Fin k, A i.val t.val*B t.val j.val)=
    ∑ t : Fin k, (evalRingHom z) (A i.val t.val)*(evalRingHom z) (B t.val j.val)
  rw [map_sum]
  simp only [map_mul]

end NLAFFTClientPolynomialMatrixCoefficientAlgebra
