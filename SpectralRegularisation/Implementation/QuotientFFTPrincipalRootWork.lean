module

public import SpectralRegularisation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTPrincipalRoot
open scoped BigOperators

variable {R : Type*} [CommRing R]

def modulus (R : Type*) [CommRing R] (D : ℕ) : Polynomial R := Polynomial.X^D+1
abbrev CoeffRing (R : Type*) [CommRing R] (D : ℕ) := AdjoinRoot (modulus R D)
def quotientRoot (R : Type*) [CommRing R] (D : ℕ) : CoeffRing R D := AdjoinRoot.root (modulus R D)

theorem quotientRoot_pow (D : ℕ) : (quotientRoot R D)^D= -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  have h:=AdjoinRoot.mk_self (f:=modulus R D)
  change AdjoinRoot.mk (modulus R D) (Polynomial.X^D+1)=0 at h
  rw [map_add,map_pow,AdjoinRoot.mk_X,map_one] at h
  exact h

theorem quotientRoot_period (D : ℕ) : (quotientRoot R D)^(2*D)=1 := by
  rw [show 2*D=D*2 by omega,pow_mul,quotientRoot_pow]
  simp

theorem quotientRoot_pow_reduce (D e : ℕ) :
    (quotientRoot R D)^e=(-1:CoeffRing R D)^(e/D)*(quotientRoot R D)^(e%D) := by
  calc
    _=(quotientRoot R D)^(e%D+D*(e/D)) := congrArg (fun n=>(quotientRoot R D)^n) (Nat.mod_add_div e D).symm
    _=(quotientRoot R D)^(e%D)*((quotientRoot R D)^D)^(e/D) := by rw [pow_add,pow_mul]
    _=_ := by rw [quotientRoot_pow];ring

theorem geom_sum_double (H k : ℕ) (w : R) (h : w^H= -1) :
    (∑i ∈ Finset.range (2*H),w^(i*k))=
      (1+(-1:R)^k)*(∑i ∈ Finset.range H,w^(i*k)) := by
  rw [show 2*H=H+H by omega,Finset.sum_range_add]
  have hs : (∑i ∈ Finset.range H,w^((H+i)*k))=
      (-1:R)^k*(∑i ∈ Finset.range H,w^(i*k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_mul,pow_add,pow_mul,h]
  rw [hs]
  ring

/-- Orthogonality over a possibly non-domain coefficient ring. A half-period
equals -1; no field root or nonzero-difference oracle is supplied. -/
theorem geom_sum_pow_two (ell : ℕ) (w : R) (h : w^(2^ell)= -1)
    (k : ℕ) (hk0 : 0 < k) (hk : k < 2^(ell+1)) :
    (∑i ∈ Finset.range (2^(ell+1)),w^(i*k))=0 := by
  induction ell generalizing w k with
  | zero =>
      have hk1 : k=1 := by norm_num at hk;omega
      have hw : w= -1 := by simpa using h
      subst k
      simp [hw,Finset.sum_range_succ]
  | succ ell ih =>
      rw [pow_succ,Nat.mul_comm (2^(ell+1)) 2,geom_sum_double (2^(ell+1)) k w h]
      obtain ⟨t,he|ho⟩:=Nat.even_or_odd' k
      · subst k
        have ht0 : 0 < t := by omega
        have ht : t < 2^(ell+1) := by rw [pow_succ] at hk;omega
        have hw : (w^2)^(2^ell)= -1 := by
          rw [←pow_mul]
          simpa only [pow_succ,Nat.mul_comm] using h
        have hs:=ih (w^2) hw t ht0 ht
        have hs' : (∑i ∈ Finset.range (2^(ell+1)),w^(i*(2*t)))=0 := by
          convert hs using 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [←pow_mul]
          congr 1
          ring
        rw [hs']
        simp
      · subst k
        have hodd : Odd (2*t+1) := ⟨t,by omega⟩
        rw [hodd.neg_one_pow]
        simp

theorem quotient_half_root (D ell step : ℕ) (hD : step*(2^ell)=D) :
    ((quotientRoot R D)^step)^(2^ell)= -1 := by
  rw [←pow_mul,hD,quotientRoot_pow]

theorem quotient_orthogonality (D ell step k : ℕ) (hD : step*(2^ell)=D)
    (hk0 : 0 < k) (hk : k < 2^(ell+1)) :
    (∑i ∈ Finset.range (2^(ell+1)),((quotientRoot R D)^step)^(i*k))=0 :=
  geom_sum_pow_two ell ((quotientRoot R D)^step) (quotient_half_root D ell step hD) k hk0 hk

end NLAQuotientFFTPrincipalRoot
