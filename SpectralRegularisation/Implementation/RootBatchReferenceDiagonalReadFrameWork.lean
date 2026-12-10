module

public import SpectralRegularisation.Implementation.RootBatchReferenceUntouchedSingletonDiagonalWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedIntegerBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem integer_bank_of_saved_prefix {n d p ptr:ℕ}{R:ℕ→ℕ→ℂ}{a b:MachineState}
    (bank:IntegerGramBank n d p R ptr a)(grows:a.indices 31≤b.indices 31)
    (keep:∀z,z<a.indices 31 → b.memory z=a.memory z):IntegerGramBank n d p R ptr b:=by
  refine ⟨bank.span.trans grows,?_⟩
  intro i j
  obtain ⟨re,im,read,other⟩:=bank.entries i j
  refine ⟨re,im,?_,other⟩
  have ix:=spatial_digit_bound_aux j.isLt i.isLt
  have bounds:=feature_element_span ix
  have span:=bank.span
  apply Eq.trans (read_complex_words ptr _ (keep _ (by omega)) (keep _ (by omega))) read
where
  spatial_digit_bound_aux {n j i:ℕ} (hj:j<n)(hi:i<n):j*n+i<n*n:=by
    have high:=Nat.mul_le_mul_right n hj
    change (j+1)*n≤n*n at high
    rw [Nat.add_mul,Nat.one_mul] at high;omega
theorem non_diagonal_column_preserved {A D W k row c:ℕ}{f g:ℕ→ℝ}(cap:W+k≤D)(col:c<W)
   (keep:∀z,(∀j,j<k → z≠nearDiagonalAddress A D W j ∧ z≠nearDiagonalAddress A D W j+1) → g z=f z):
   NLAPolynomialDegree.readComplex g (A+2*(row*D+c)) 0=NLAPolynomialDegree.readComplex f (A+2*(row*D+c)) 0:=by
  have word (u v:ℕ)(hu:u<2)(hv:v<2)(j:ℕ)(hj:j<k):A+2*(row*D+c)+u≠nearDiagonalAddress A D W j+v:=by
    intro eq
    unfold nearDiagonalAddress at eq
    have same:row*D+c=(W+j)*D+(W+j):=by omega
    have divs:=word_digits (by omega:c<D) (by omega:W+j<D) same
    omega
  have mem (u:ℕ)(hu:u<2):g (A+2*(row*D+c)+u)=f (A+2*(row*D+c)+u):=by
    apply keep
    intro j hj
    exact ⟨by simpa using word u 0 hu (by decide) j hj,word u 1 hu (by decide) j hj⟩
  exact read_complex_words _ 0 (mem 0 (by decide)) (mem 1 (by decide))
end NLARootBatch.MomentGeometry
end
