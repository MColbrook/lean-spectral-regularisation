module

public import SpectralRegularisation.Implementation.QuotientFFTOrthogonalityWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTButterfly
open scoped BigOperators
open NLAQuotientFFTOrthogonality
variable {R : Type*} [CommRing R]

theorem sum_even_odd (H : ℕ) (f : ℕ → R) :
    (∑i ∈ Finset.range (2*H),f i)=
      (∑i ∈ Finset.range H,f (2*i))+(∑i ∈ Finset.range H,f (2*i+1)) := by
  induction H with
  | zero => simp
  | succ H ih =>
      rw [show 2*(H+1)=2*H+1+1 by omega,Finset.sum_range_succ,
        Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ]
      ring

theorem transform_even_odd (H : ℕ) (w : R) (a : ℕ → R) (j : ℕ) :
    transform (2*H) w a j=
      transform H (w^2) (fun i=>a (2*i)) j+
      w^j*transform H (w^2) (fun i=>a (2*i+1)) j := by
  unfold transform
  rw [sum_even_odd,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [←pow_mul]
    congr 2
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    rw [←pow_mul,show (2*i+1)*j=j+2*(i*j) by ring,pow_add]
    ring

theorem transform_period (n : ℕ) (w : R) (hw : w^n=1) (a : ℕ → R) (j : ℕ) :
    transform n w a (j+n)=transform n w a j := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.mul_add,pow_add,show i*n=n*i by ring,pow_mul w n i,hw,one_pow,mul_one]

def fastTransform : ℕ → R → (ℕ → R) → ℕ → R
  | 0,_,a,_ => a 0
  | ell+1,w,a,j =>
      if j < 2^ell then
        fastTransform ell (w^2) (fun i=>a (2*i)) j+
          w^j*fastTransform ell (w^2) (fun i=>a (2*i+1)) j
      else
        fastTransform ell (w^2) (fun i=>a (2*i)) (j-2^ell)-
          w^(j-2^ell)*fastTransform ell (w^2) (fun i=>a (2*i+1)) (j-2^ell)

/-- Radix-two butterflies compute the DFT over a ring with a dyadic half-root.
Only ring additions and powers of the formal monomial occur in this identity. -/
theorem fastTransform_eq (ell : ℕ) (w : R)
    (hw : 0 < ell → w^(2^(ell-1))= -1) (a : ℕ → R) (j : ℕ) (hj : j < 2^ell) :
    fastTransform ell w a j=transform (2^ell) w a j := by
  induction ell generalizing w a j with
  | zero =>
      have hj0 : j=0:=by simpa using hj
      subst j
      simp [fastTransform,transform]
  | succ ell ih =>
      have hhalf : w^(2^ell)= -1:=by simpa using hw (by omega)
      have hchild : 0 < ell → (w^2)^(2^(ell-1))= -1 := by
        intro he
        have hp : 2*2^(ell-1)=2^ell := by
          conv_rhs => rw [show ell=(ell-1)+1 by omega,pow_succ]
          omega
        rw [←pow_mul,hp,hhalf]
      have hperiod : (w^2)^(2^ell)=1 := by
        rw [←pow_mul,show 2*2^ell=2^ell*2 by omega,pow_mul,hhalf]
        simp
      have hlen : 2^(ell+1)=2*2^ell:=by rw [pow_succ];omega
      rw [fastTransform]
      by_cases hjlow : j < 2^ell
      · rw [ite_eq_left hjlow,ih (w^2) hchild _ j hjlow,ih (w^2) hchild _ j hjlow,
          hlen,transform_even_odd]
      · have hjhigh : j-2^ell < 2^ell := by rw [pow_succ] at hj;omega
        have hsplit : j=(j-2^ell)+2^ell:=by omega
        rw [ite_eq_right hjlow,ih (w^2) hchild _ _ hjhigh,ih (w^2) hchild _ _ hjhigh,
          hlen,transform_even_odd]
        conv_rhs => rw [hsplit,pow_add,hhalf,transform_period (2^ell) (w^2) hperiod,
          transform_period (2^ell) (w^2) hperiod]
        ring

end NLAQuotientFFTButterfly
