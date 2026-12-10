module

public import SpectralRegularisation.Implementation.QuotientFFTPrincipalRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTOrthogonality
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot

variable {R : Type*} [CommRing R]

theorem period_from_half (ell : ℕ) (w : R) (h : w^(2^ell)= -1) : w^(2^(ell+1))=1 := by
  rw [pow_succ,pow_mul,h]
  simp

theorem pow_mod_period (n : ℕ) (w : R) (h : w^n=1) (e : ℕ) : w^e=w^(e%n) := by
  calc
    _=w^(e%n+n*(e/n)):=congrArg (fun k=>w^k) (Nat.mod_add_div e n).symm
    _=w^(e%n)*(w^n)^(e/n):=by rw [pow_add,pow_mul]
    _=_:=by rw [h];simp

theorem sum_orthogonal (ell : ℕ) (w : R) (h : w^(2^ell)= -1) (k : ℕ) :
    (∑i ∈ Finset.range (2^(ell+1)),w^(i*k))=
      if k%(2^(ell+1))=0 then ((2^(ell+1):ℕ):R) else 0 := by
  let n:=2^(ell+1)
  have hp : w^n=1:=period_from_half ell w h
  have he : (∑i ∈ Finset.range n,w^(i*k))=(∑i ∈ Finset.range n,w^(i*(k%n))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.mul_comm i k,pow_mul,pow_mod_period n w hp k,←pow_mul,Nat.mul_comm (k%n) i]
  change (∑i ∈ Finset.range n,w^(i*k))=if k%n=0 then (n: R) else 0
  rw [he]
  by_cases hk : k%n=0
  · simp [hk]
  · rw [ite_eq_right hk]
    exact geom_sum_pow_two ell w h (k%n) (by omega) (Nat.mod_lt _ (by dsimp [n];positivity))

theorem shifted_index (n i t : ℕ) (hi : i < n) (ht : t < n) :
    (i+(n-t))%n=0 ↔ i=t := by
  constructor
  · intro he
    by_contra hit
    rcases lt_or_gt_of_ne hit with hlt|hgt
    · have heLt : i+(n-t) < n:=by omega
      rw [Nat.mod_eq_of_lt heLt] at he
      omega
    · have heq : i+(n-t)=n+(i-t):=by omega
      have hd : i-t < n:=by omega
      simp only [heq,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_eq_of_lt hd] at he
      omega
  · intro hit
    subst t
    rw [show i+(n-i)=n by omega,Nat.mod_self]

theorem character_inner (ell : ℕ) (w : R) (h : w^(2^ell)= -1)
    (i t : ℕ) (hi : i < 2^(ell+1)) (ht : t < 2^(ell+1)) :
    (∑j ∈ Finset.range (2^(ell+1)),w^(i*j)*w^(j*(2^(ell+1)-t)))=
      if i=t then ((2^(ell+1):ℕ):R) else 0 := by
  calc
    _=(∑j ∈ Finset.range (2^(ell+1)),w^(j*(i+(2^(ell+1)-t)))):=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [←pow_add]
      congr 1
      ring
    _=if (i+(2^(ell+1)-t))%(2^(ell+1))=0 then ((2^(ell+1):ℕ):R) else 0:=
      sum_orthogonal ell w h _
    _=_:=by simp only [shifted_index (2^(ell+1)) i t hi ht]

def transform (n : ℕ) (w : R) (a : ℕ → R) (j : ℕ) : R :=
  ∑i ∈ Finset.range n,a i*w^(i*j)

def inverseRaw (n : ℕ) (w : R) (a : ℕ → R) (t : ℕ) : R :=
  ∑j ∈ Finset.range n,a j*w^(j*(n-t))

/-- An unscaled inverse identity in a possibly non-domain coefficient ring.
The actual coefficient-array kernel will apply the computed dyadic scale. -/
theorem inverse_transform (ell : ℕ) (w : R) (h : w^(2^ell)= -1)
    (a : ℕ → R) (t : ℕ) (ht : t < 2^(ell+1)) :
    inverseRaw (2^(ell+1)) w (transform (2^(ell+1)) w a) t=((2^(ell+1):ℕ):R)*a t := by
  calc
    _=∑i ∈ Finset.range (2^(ell+1)),a i*
        (∑j ∈ Finset.range (2^(ell+1)),w^(i*j)*w^(j*(2^(ell+1)-t))) := by
      simp only [inverseRaw,transform,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _=∑i ∈ Finset.range (2^(ell+1)),if i=t then a i*((2^(ell+1):ℕ):R) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [character_inner ell w h i t (Finset.mem_range.mp hi) ht]
      split_ifs <;> simp
    _=a t*((2^(ell+1):ℕ):R):=by simp [ht]
    _=_:=mul_comm _ _

end NLAQuotientFFTOrthogonality
