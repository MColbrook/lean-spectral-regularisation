module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTraversalStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.MomentGeometry

theorem feature_prior_words {B k r s h h' j j' i length:ℕ} (c:Fin r) (e:Fin s)
    (ord:h'*k+j'<h*k+j) (count:length≤k) (fit:i<length) {a f:ℕ→ℝ}
    (keep:∀ z,z<featureSlabSlot B k (r*s) h j → f z=a z):
    NLAPolynomialDegree.readComplex f (featureSlabSlot B k (r*s) h' j') ((i*r+c.val)*s+e.val)=
    NLAPolynomialDegree.readComplex a (featureSlabSlot B k (r*s) h' j') ((i*r+c.val)*s+e.val):=by
  have h1:=Nat.mul_le_mul_right r fit
  change (i+1)*r≤length*r at h1
  rw [Nat.add_mul,Nat.one_mul] at h1
  have h2:=Nat.mul_le_mul_right s (show i*r+c.val+1≤length*r by have:=c.isLt;omega)
  rw [Nat.add_mul,Nat.one_mul] at h2
  have endp:=feature_slab_disjoint (B:=B) (q:=r*s) ord count
  rw [←Nat.mul_assoc length r s] at endp
  apply read_complex_words <;> apply keep <;> have:=e.isLt <;>omega

theorem feature_earlier_order {k h j g:ℕ} (i:Fin k) (before:featureEarlier h j g i.val):
    g*k+i.val<h*k+j:=by
  rcases before with le|⟨rfl,lt⟩
  · have row:=Nat.mul_le_mul_right k le
    change (g+1)*k≤h*k at row
    rw [Nat.add_mul,Nat.one_mul] at row
    have il:=i.isLt
    omega
  · omega

end NLARootBatch.MomentGeometry
end
