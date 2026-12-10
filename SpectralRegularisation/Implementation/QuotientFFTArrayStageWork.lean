module

public import SpectralRegularisation.Implementation.QuotientFFTEncodingHomWork
public import SpectralRegularisation.Implementation.QuotientFFTStockhamWork
public import SpectralRegularisation.Implementation.RootQuotientFFTSignedRotationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTArrayStage
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTEncodingHom NLAQuotientFFTStockham
open NLARootQuotientFFTSignedRotation

theorem encoded_ext (D : ℕ) (a b : ℕ → ℂ) (h : ∀i,i < D → a i=b i) :
    encoded D a=encoded D b := by
  rw [encoded_sum,encoded_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem encoded_rotate (D s : ℕ) (a : ℕ → ℂ) (hs : s ≤ D) :
    encoded D (rotate D s a)=(quotientRoot ℂ D)^s*encoded D a := by
  have h:=encodeAt_rotate (AdjoinRoot.of (modulus ℂ D)) (quotientRoot ℂ D) D s a hs
    (quotientRoot_pow D)
  simpa only [encodeAt,←encoded_sum] using h

/-- A physical pass need only establish the two coefficient formulas below.
Its encoded output then satisfies the proved Stockham stage invariant. -/
theorem coefficient_stage (D step s g : ℕ) (hD : step*(g*(2^s))=D) (hD0 : 0 < D)
    (a : ℕ → CoeffRing ℂ D) (x y : ℕ → ℕ → ℂ)
    (hx : Invariant s (2*g) ((quotientRoot ℂ D)^step) a (fun q=>encoded D (x q)))
    (hlo : ∀t,t < g → ∀j,j < 2^s → ∀i,i < D →
      y (t*(2*(2^s))+j) i=x (t*(2^s)+j) i+
        rotate D (step*(g*j)) (x ((t+g)*(2^s)+j)) i)
    (hhi : ∀t,t < g → ∀j,j < 2^s → ∀i,i < D →
      y (t*(2*(2^s))+j+2^s) i=x (t*(2^s)+j) i-
        rotate D (step*(g*j)) (x ((t+g)*(2^s)+j)) i) :
    Invariant (s+1) g ((quotientRoot ℂ D)^step) a (fun q=>encoded D (y q)) := by
  apply stage_invariant s g ((quotientRoot ℂ D)^step) a _ _ hx
  · intro t ht j hj
    have hs : step*(g*j) ≤ D:=Nat.le_of_lt (twiddle_lt D step g (2^s) j hD hD0 hj)
    rw [encoded_ext D (y (t*(2*(2^s))+j))
      (fun i=>x (t*(2^s)+j) i+rotate D (step*(g*j)) (x ((t+g)*(2^s)+j)) i)
      (hlo t ht j hj),encoded_add,encoded_rotate D _ _ hs]
    congr 2
    rw [←pow_mul,←pow_mul]
  · intro t ht j hj
    have hs : step*(g*j) ≤ D:=Nat.le_of_lt (twiddle_lt D step g (2^s) j hD hD0 hj)
    rw [encoded_ext D (y (t*(2*(2^s))+j+2^s))
      (fun i=>x (t*(2^s)+j) i-rotate D (step*(g*j)) (x ((t+g)*(2^s)+j)) i)
      (hhi t ht j hj),encoded_sub,encoded_rotate D _ _ hs]
    congr 2
    rw [←pow_mul,←pow_mul]

end NLAQuotientFFTArrayStage
