module

public import SpectralRegularisation.Implementation.RootQuotientProductCodecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientProductBridge
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTOrthogonality NLAQuotientFFTConvolution
open NLAQuotientFFTBlockPacking NLAQuotientFFTOverlap

variable {R : Type*} [CommRing R]

def decodedBlocks (L : ℕ) (scalar : R) (third : ℕ→ℕ→R) (t i : ℕ) : R :=
  scalar*third (reversedIndex L t) i

/-- Only finite coefficient facts about the two forward transforms, pointwise
quotient products, and third transform. No machine execution premise occurs. -/
structure TransformFacts (ell m b : ℕ) (w : CoeffRing R (2*b)) (scalar : R)
    (a c : ℕ→R) (left right first second products third : ℕ→ℕ→R) : Prop where
  capacity : 2*m ≤ 2^(ell+1)
  halfRoot : w^(2^ell)= -1
  inverseScale : AdjoinRoot.mk (modulus R (2*b)) (Polynomial.C scalar)*
    ((2^(ell+1):ℕ):CoeffRing R (2*b))=1
  leftPacked : ∀q,q < 2^(ell+1) → encoded (2*b) (left q)=
    if q < m then AdjoinRoot.mk (modulus R (2*b)) (blockPolynomial b a q) else 0
  rightPacked : ∀q,q < 2^(ell+1) → encoded (2*b) (right q)=
    if q < m then AdjoinRoot.mk (modulus R (2*b)) (blockPolynomial b c q) else 0
  firstForward : ∀q,q < 2^(ell+1) → encoded (2*b) (first q)=
    transform (2^(ell+1)) w (fun r=>encoded (2*b) (left r)) q
  secondForward : ∀q,q < 2^(ell+1) → encoded (2*b) (second q)=
    transform (2^(ell+1)) w (fun r=>encoded (2*b) (right r)) q
  pointwise_eq : ∀q,q < 2^(ell+1) → encoded (2*b) (products q)=
    encoded (2*b) (first q)*encoded (2*b) (second q)
  thirdForward : ∀q,q < 2^(ell+1) → encoded (2*b) (third q)=
    transform (2^(ell+1)) w (fun r=>encoded (2*b) (products r)) q

theorem decoded_class (ell m b : ℕ) (w : CoeffRing R (2*b)) (scalar : R)
    (a c : ℕ→R) (left right first second products third : ℕ→ℕ→R)
    (h : TransformFacts ell m b w scalar a c left right first second products third)
    (t : ℕ) (ht : t < 2^(ell+1)) :
    encoded (2*b) (decodedBlocks (2^(ell+1)) scalar third t)=
      AdjoinRoot.mk (modulus R (2*b)) (((packedPolynomial m b a)*
        (packedPolynomial m b c)).coeff t) := by
  have hL : 0 < 2^(ell+1) := pow_pos (by decide) _
  have hr:=reversedIndex_lt (2^(ell+1)) t hL ht
  have he : transform (2^(ell+1)) w (fun q=>encoded (2*b) (products q))
      (reversedIndex (2^(ell+1)) t)=
      transform (2^(ell+1)) w
        (fun q=>transform (2^(ell+1)) w (fun r=>encoded (2*b) (left r)) q*
          transform (2^(ell+1)) w (fun r=>encoded (2*b) (right r)) q)
        (reversedIndex (2^(ell+1)) t) := by
    apply transform_prefix_ext
    intro q hq
    rw [h.pointwise_eq q hq,h.firstForward q hq,h.secondForward q hq]
  change encoded (2*b) (fun i=>scalar*third (reversedIndex (2^(ell+1)) t) i)=_
  rw [encoded_scale,h.thirdForward _ hr,he]
  exact recover_block_product ell m b (2*b) h.capacity w
    (AdjoinRoot.mk (modulus R (2*b)) (Polynomial.C scalar))
    h.halfRoot h.inverseScale a c
    (fun q=>encoded (2*b) (left q)) (fun q=>encoded (2*b) (right q))
    h.leftPacked h.rightPacked t ht

theorem decoded_block_coefficients [Nontrivial R] (ell m b : ℕ)
    (w : CoeffRing R (2*b)) (scalar : R) (a c : ℕ→R)
    (left right first second products third : ℕ→ℕ→R) (hb : 0 < b)
    (h : TransformFacts ell m b w scalar a c left right first second products third)
    (t : ℕ) (ht : t < 2^(ell+1)) :
    ∀i,i < 2*b → decodedBlocks (2^(ell+1)) scalar third t i=
      (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff i :=
  block_class_injective m b hb a c t (decodedBlocks (2^(ell+1)) scalar third t)
    (decoded_class ell m b w scalar a c left right first second products third h t ht)

theorem ordinary_product_coefficients [Nontrivial R] (ell m b : ℕ)
    (w : CoeffRing R (2*b)) (scalar : R) (a c : ℕ→R)
    (left right first second products third : ℕ→ℕ→R) (hb : 0 < b)
    (hsize : 2*m=2^(ell+1))
    (h : TransformFacts ell m b w scalar a c left right first second products third)
    (j : ℕ) :
    overlapDecoded (2^(ell+1)-1) b (2*b)
      (decodedBlocks (2^(ell+1)) scalar third) j=
      ((prefixPolynomial (m*b) a)*(prefixPolynomial (m*b) c)).coeff j := by
  have hOut : ∀t,t < 2*m-1 → ∀i,i < 2*b →
      decodedBlocks (2^(ell+1)) scalar third t i=
        (((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff i := by
    intro t ht i hi
    exact decoded_block_coefficients ell m b w scalar a c
      left right first second products third hb h t (by omega) i hi
  simpa only [hsize] using
    overlap_ordinary_product m b a c (decodedBlocks (2^(ell+1)) scalar third) hOut j

end NLARootQuotientProductBridge
end
