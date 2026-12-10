module

public import SpectralRegularisation.Implementation.QuotientFFTConvolutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTBlockPacking
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec NLAQuotientFFTConvolution
variable {R : Type*} [CommRing R]

theorem prefixPolynomial_add (n m : ℕ) (a : ℕ → R) :
    prefixPolynomial (n+m) a=prefixPolynomial n a+
      Polynomial.X^n*prefixPolynomial m (fun i=>a (n+i)) := by
  ext j
  simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow_mul',prefixPolynomial_coeff]
  split_ifs <;> try omega
  all_goals simp only [zero_add,add_zero]
  all_goals congr 1 <;> omega

def blockPolynomial (b : ℕ) (a : ℕ → R) (q : ℕ) : Polynomial R :=
  prefixPolynomial b (fun i=>a (q*b+i))

def packedPolynomial (m b : ℕ) (a : ℕ → R) : Polynomial (Polynomial R) :=
  prefixPolynomial m (blockPolynomial b a)

theorem prefixPolynomial_blocks (m b : ℕ) (a : ℕ → R) :
    prefixPolynomial (m*b) a=
      ∑q ∈ Finset.range m,Polynomial.X^(q*b)*blockPolynomial b a q := by
  induction m with
  | zero => simp [prefixPolynomial]
  | succ m ih =>
      rw [Nat.succ_mul,prefixPolynomial_add,ih,Finset.sum_range_succ]
      rfl

theorem packedPolynomial_eval (m b : ℕ) (a : ℕ → R) :
    (packedPolynomial m b a).eval (Polynomial.X^b)=prefixPolynomial (m*b) a := by
  rw [prefixPolynomial_blocks]
  simp only [packedPolynomial,prefixPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←pow_mul,Nat.mul_comm b q]
  exact mul_comm _ _

/-- Packing and overlap decoding are an exact polynomial substitution. -/
theorem packed_product_eval (m b : ℕ) (a c : ℕ → R) :
    ((packedPolynomial m b a)*(packedPolynomial m b c)).eval (Polynomial.X^b)=
      (prefixPolynomial (m*b) a)*(prefixPolynomial (m*b) c) := by
  rw [Polynomial.eval_mul,packedPolynomial_eval,packedPolynomial_eval]

theorem prefix_product_last_zero (m : ℕ) (a c : ℕ → R) (j : ℕ) (hj : 2*m ≤ j+1) :
    ((prefixPolynomial m a)*(prefixPolynomial m c)).coeff j=0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have he:=Finset.mem_antidiagonal.mp hx
  rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
  by_cases ha : x.1 < m
  · rw [ite_eq_left ha,ite_eq_right (show ¬x.2 < m by omega),mul_zero]
  · rw [ite_eq_right ha,zero_mul]

theorem block_product_high_zero (m b : ℕ) (a c : ℕ → R) (t j : ℕ) (hj : 2*b ≤ j) :
    (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff j=0 := by
  unfold packedPolynomial
  rw [Polynomial.coeff_mul]
  simp only [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro x hx
  rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
  split_ifs <;> try simp only [zero_mul,mul_zero,Polynomial.coeff_zero]
  exact prefix_product_high_zero b (fun i=>a (x.1*b+i)) (fun i=>c (x.2*b+i)) j hj

theorem block_product_degree (m b : ℕ) (a c : ℕ → R) (t : ℕ) :
    (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).degree <
      ((2*b:ℕ):WithBot ℕ) :=
  (Polynomial.degree_lt_iff_coeff_zero _ (2*b)).mpr
    (fun j hj=>block_product_high_zero m b a c t j hj)

theorem map_prefixPolynomial {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (a : ℕ → R) :
    (prefixPolynomial m a).map f=prefixPolynomial m (fun i=>f (a i)) := by
  ext j
  simp only [Polynomial.coeff_map,prefixPolynomial_coeff]
  split_ifs <;> simp only [map_zero]

theorem mapped_block_product_coeff (m b D : ℕ) (a c : ℕ → R) (t : ℕ) :
    ((prefixPolynomial m (fun q=>AdjoinRoot.mk (modulus R D) (blockPolynomial b a q)))*
      (prefixPolynomial m (fun q=>AdjoinRoot.mk (modulus R D) (blockPolynomial b c q)))).coeff t=
      AdjoinRoot.mk (modulus R D) (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t) := by
  rw [←map_prefixPolynomial,←map_prefixPolynomial,←Polynomial.map_mul,Polynomial.coeff_map]
  rfl

/-- The quotient transform recovers the genuine block-convolution class. -/
theorem recover_block_product (ell m b D : ℕ) (hm : 2*m ≤ 2^(ell+1))
    (w u : CoeffRing R D) (hw : w^(2^ell)= -1) (hu : u*((2^(ell+1):ℕ):CoeffRing R D)=1)
    (a c : ℕ → R) (A B : ℕ → CoeffRing R D)
    (hA : ∀i,i < 2^(ell+1) → A i=if i < m then AdjoinRoot.mk (modulus R D) (blockPolynomial b a i) else 0)
    (hB : ∀i,i < 2^(ell+1) → B i=if i < m then AdjoinRoot.mk (modulus R D) (blockPolynomial b c i) else 0)
    (t : ℕ) (ht : t < 2^(ell+1)) :
    u*NLAQuotientFFTOrthogonality.transform (2^(ell+1)) w
      (fun j=>NLAQuotientFFTOrthogonality.transform (2^(ell+1)) w A j*
        NLAQuotientFFTOrthogonality.transform (2^(ell+1)) w B j)
      (reversedIndex (2^(ell+1)) t)=
      AdjoinRoot.mk (modulus R D) (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t) := by
  rw [recover_ordinary_product ell m hm w u hw hu _ _ A B hA hB t ht]
  exact mapped_block_product_coeff m b D a c t

theorem block_class_injective [Nontrivial R] (m b : ℕ) (hb : 0 < b) (a c : ℕ → R)
    (t : ℕ) (out : ℕ → R)
    (h : encoded (2*b) out=AdjoinRoot.mk (modulus R (2*b))
      (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t)) :
    ∀j,j < 2*b → out j=(((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff j := by
  have henc : encoded (2*b) out=encoded (2*b)
      (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff := by
    unfold encoded
    rw [prefixPolynomial_recover (2*b) _ (block_product_degree m b a c t)]
    exact h
  exact encoded_injective_prefix (2*b) (by omega) _ _ henc

end NLAQuotientFFTBlockPacking
