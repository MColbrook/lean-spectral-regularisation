module

public import SpectralRegularisation.Implementation.RootBatchReferencePrepareListedFeatureWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem feature_pair_inj {r i j c d:ℕ} (hc:c<r) (hd:d<r) (eq:i*r+c=j*r+d):i=j ∧ c=d:=by
  have b:=congrArg (fun n:ℕ=>n%r) eq
  have cd:c=d:=by simpa [Nat.add_mod,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd] using b
  have ir:i*r=j*r:=by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) ir,cd⟩
theorem feature_pair_row {r j c total:ℕ} (inside:j*r+c<total*r):j<total:=by
  by_contra notlt
  have p:=Nat.mul_le_mul_right r (show total≤j by omega)
  omega
theorem feature_element_span {i n:ℕ} (fit:i<n):2*i+1<2*n:=by omega

theorem read_complex_words {a b:ℕ→ℝ} (B e:ℕ)
    (re:b (B+2*e)=a (B+2*e)) (im:b (B+2*e+1)=a (B+2*e+1)):
    NLAPolynomialDegree.readComplex b B e=NLAPolynomialDegree.readComplex a B e:=by
  apply Complex.ext
  · exact re
  · exact im

theorem chunk_flat_read (a:ℕ→ℝ) (B pos s e:ℕ):
    NLAPolynomialDegree.readComplex a (B+2*(pos*s)) e=NLAPolynomialDegree.readComplex a B (pos*s+e):=by
  unfold NLAPolynomialDegree.readComplex
  simp only [Nat.mul_add,Nat.add_assoc]

theorem data_before_chunk (B pos s:ℕ) {old e:ℕ} (earlier:old<pos) (term:e<s):
    B+2*(old*s+e)+1<B+2*(pos*s):=by
  have h:=Nat.mul_le_mul_right s (show old+1≤pos by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega
end NLARootBatch.MomentGeometry
end
