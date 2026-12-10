module

public import SpectralRegularisation.Implementation.QuotientFFTPrincipalRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTCoefficientCodec
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot
variable {R : Type*} [CommRing R]

def prefixPolynomial (n : ℕ) (a : ℕ → R) : Polynomial R :=
  ∑i ∈ Finset.range n,Polynomial.monomial i (a i)

theorem prefixPolynomial_coeff (n : ℕ) (a : ℕ → R) (j : ℕ) :
    (prefixPolynomial n a).coeff j=if j < n then a j else 0 := by
  classical
  simp [prefixPolynomial,Polynomial.coeff_monomial]

theorem prefixPolynomial_degree (n : ℕ) (a : ℕ → R) :
    (prefixPolynomial n a).degree < (n:WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ n).mpr
  intro j hj
  rw [prefixPolynomial_coeff,if_neg (by omega)]

theorem prefixPolynomial_recover (n : ℕ) (p : Polynomial R) (hp : p.degree < (n:WithBot ℕ)) :
    prefixPolynomial n p.coeff=p := by
  ext j
  rw [prefixPolynomial_coeff]
  by_cases hj : j < n
  · simp only [if_pos hj]
  · rw [if_neg hj]
    exact ((Polynomial.degree_lt_iff_coeff_zero p n).mp hp j (by omega)).symm

theorem prefixPolynomial_sub (n : ℕ) (a b : ℕ → R) :
    prefixPolynomial n (fun i=>a i-b i)=prefixPolynomial n a-prefixPolynomial n b := by
  ext j
  simp only [prefixPolynomial_coeff,Polynomial.coeff_sub]
  split_ifs <;> simp

theorem prefixPolynomial_split (D : ℕ) (a : ℕ → R) :
    prefixPolynomial (2*D) a=prefixPolynomial D a+
      Polynomial.X^D*prefixPolynomial D (fun i=>a (D+i)) := by
  ext j
  simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow_mul',prefixPolynomial_coeff]
  split_ifs <;> try omega
  all_goals simp only [zero_add,add_zero]
  all_goals congr 1 <;> omega

def encoded (D : ℕ) (a : ℕ → R) : CoeffRing R D :=
  AdjoinRoot.mk (modulus R D) (prefixPolynomial D a)

theorem encoded_fold (D : ℕ) (a : ℕ → R) :
    encoded D (fun i=>a i-a (D+i))=
      AdjoinRoot.mk (modulus R D) (prefixPolynomial (2*D) a) := by
  unfold encoded
  rw [prefixPolynomial_sub,prefixPolynomial_split,map_sub,map_add,map_mul,map_pow,AdjoinRoot.mk_X]
  have hp : (AdjoinRoot.root (modulus R D))^D= -1:=quotientRoot_pow D
  rw [hp]
  simp [sub_eq_add_neg]

theorem prefix_product_high_zero (D : ℕ) (a b : ℕ → R) (j : ℕ) (hj : 2*D ≤ j) :
    ((prefixPolynomial D a)*(prefixPolynomial D b)).coeff j=0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have he:=Finset.mem_antidiagonal.mp hx
  rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
  by_cases ha : x.1 < D
  · rw [if_pos ha,if_neg (show ¬x.2 < D by omega),mul_zero]
  · rw [if_neg ha,zero_mul]

/-- A recursive ordinary product of capacity D followed by one subtraction
per coefficient is exactly multiplication in the negacyclic coefficient ring. -/
theorem product_fold (D : ℕ) (a b : ℕ → R) :
    encoded D (fun i=>((prefixPolynomial D a)*(prefixPolynomial D b)).coeff i-
      ((prefixPolynomial D a)*(prefixPolynomial D b)).coeff (D+i))=encoded D a*encoded D b := by
  have hd : ((prefixPolynomial D a)*(prefixPolynomial D b)).degree < ((2*D:ℕ):WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ (2*D)).mpr (fun j hj=>prefix_product_high_zero D a b j hj)
  have h:=encoded_fold D ((prefixPolynomial D a)*(prefixPolynomial D b)).coeff
  rw [prefixPolynomial_recover (2*D) _ hd,map_mul] at h
  exact h

theorem modulus_monic (D : ℕ) (hD : 0 < D) : (modulus R D).Monic := by
  simpa only [modulus,Polynomial.C_1] using Polynomial.monic_X_pow_add_C (1:R) (by omega : D≠0)

theorem modulus_degree [Nontrivial R] (D : ℕ) (hD : 0 < D) :
    (modulus R D).degree=(D:WithBot ℕ) := by
  simpa only [modulus,Polynomial.C_1] using Polynomial.degree_X_pow_add_C hD (1:R)

theorem encoded_injective_prefix [Nontrivial R] (D : ℕ) (hD : 0 < D) (a b : ℕ → R)
    (h : encoded D a=encoded D b) : ∀i,i < D → a i=b i := by
  have hm:=modulus_monic (R:=R) D hD
  have hd:=modulus_degree (R:=R) D hD
  have hA : prefixPolynomial D a %ₘ modulus R D=prefixPolynomial D a :=
    (Polynomial.modByMonic_eq_self_iff hm).mpr (by rw [hd];exact prefixPolynomial_degree D a)
  have hB : prefixPolynomial D b %ₘ modulus R D=prefixPolynomial D b :=
    (Polynomial.modByMonic_eq_self_iff hm).mpr (by rw [hd];exact prefixPolynomial_degree D b)
  change AdjoinRoot.mk (modulus R D) (prefixPolynomial D a)=
    AdjoinRoot.mk (modulus R D) (prefixPolynomial D b) at h
  have hp:=congrArg (AdjoinRoot.modByMonicHom hm) h
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,hA,hB] at hp
  intro i hi
  have hc:=congrArg (fun p : Polynomial R=>p.coeff i) hp
  simpa only [prefixPolynomial_coeff,if_pos hi] using hc

end NLAQuotientFFTCoefficientCodec
