module

public import SpectralRegularisation.Implementation.RootBatchReferenceWholeTaylorSingletonAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
def nearDiagonalAddress(A D W label:ℕ):ℕ:=A+2*((W+label)*D+(W+label))
theorem near_diagonal_outside {A D W k q h j y off:ℕ}(cap:W+k≤D)(row:y<k)(cols:(h*k+j)*q+q≤W)(part:off<2):
    ¬atlasColumnRegion A D k q h j (nearDiagonalAddress A D W y+off):=by
  rintro ⟨R,b,o,eq⟩
  unfold nearDiagonalAddress atlasColumnWord at eq
  have digit:=b.isLt;have low:=o.isLt
  have exactWord:(W+y)*D+(W+y)=R.val*D+((h*k+j)*q+b.val):=by omega
  have falseEq:=(word_digits (by omega : W+y<D) (by omega : (h*k+j)*q+b.val<D) exactWord).2
  omega
theorem near_diagonal_live {A D W k y off:ℕ}(cap:W+k≤D)(row:y<k)(part:off<2):
    nearDiagonalAddress A D W y+off<A+2*D^2:=by
  have high:=Nat.mul_le_mul_right D (show W+y<D by omega)
  change (W+y+1)*D≤D*D at high
  rw [Nat.add_mul,Nat.one_mul] at high;unfold nearDiagonalAddress;rw [pow_two];omega
theorem diagonal_survives_mixed_sweep {A D W k q T:ℕ}{entered final:ℕ→ℝ}(room:W+k≤D)(fit:(T+1)*k*q≤W)
    (frame:∀z,z<A+2*D^2 → (∀h,h≤T → ∀j:Fin k,¬atlasColumnRegion A D k q h j.val z) → final z=entered z)(y:Fin k):
    NLAPolynomialDegree.readComplex final (nearDiagonalAddress A D W y.val) 0=
      NLAPolynomialDegree.readComplex entered (nearDiagonalAddress A D W y.val) 0:=by
  have relation(off:ℕ)(o:off<2):final (nearDiagonalAddress A D W y.val+off)=entered (nearDiagonalAddress A D W y.val+off):=by
    apply frame _ (near_diagonal_live room y.isLt o)
    intro h ht i;exact near_diagonal_outside room y.isLt (atlas_coarse_fits (h:=h) (by omega) i.isLt fit) o
  exact read_complex_words _ 0 (relation 0 (by decide)) (relation 1 (by decide))
end NLARootBatch.MomentGeometry
end
