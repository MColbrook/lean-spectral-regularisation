module

public import SpectralRegularisation

@[expose] public section

/-! Signed coefficient rotation for formal negacyclic quotient rings.
The root is only proof semantics; the array operation uses index arithmetic,
copying and sign changes and does not evaluate an algebraic root. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTSignedRotation
open Finset

def rotate (D s : ℕ) (a : ℕ→ℂ) (j : ℕ) : ℂ :=
  if s≤j then a (j-s) else -a (j+D-s)

def encodeAt {R : Type*} [CommRing R] (f : ℂ→+*R) (z : R) (D : ℕ) (a : ℕ→ℂ) : R :=
  ∑j ∈ Finset.range D,f (a j)*z^j

theorem rotate_zero (D : ℕ) (a : ℕ→ℂ) : rotate D 0 a=a := by
  funext j
  simp [rotate]

theorem rotate_low (D s j : ℕ) (a : ℕ→ℂ) (hj : j<s) :
    rotate D s a j=-a (j+D-s) := by
  simp [rotate,show ¬s≤j by omega]

theorem rotate_high (D s j : ℕ) (a : ℕ→ℂ) (hj : s≤j) :
    rotate D s a j=a (j-s) := by simp [rotate,hj]

theorem source_index_lt (D s j : ℕ) (hs : s≤D) (hj : j<D) :
    (if s≤j then j-s else j+D-s)<D := by
  split_ifs <;> omega

theorem encodeAt_rotate {R : Type*} [CommRing R] (f : ℂ→+*R) (z : R)
    (D s : ℕ) (a : ℕ→ℂ) (hs : s≤D) (hz : z^D=-1) :
    encodeAt f z D (rotate D s a)=z^s*encodeAt f z D a := by
  classical
  have hr:=Finset.sum_range_add (fun j => f (rotate D s a j)*z^j) s (D-s)
  rw [show s+(D-s)=D by omega] at hr
  have ho:=Finset.sum_range_add (fun j => f (a j)*z^j) (D-s) s
  rw [Nat.sub_add_cancel hs] at ho
  have hlo : (∑j ∈ Finset.range s,f (rotate D s a j)*z^j)=
      -(∑j ∈ Finset.range s,f (a ((D-s)+j))*z^j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rotate_low D s j a (Finset.mem_range.mp hj),map_neg]
    have hi : j+D-s=(D-s)+j := by omega
    rw [hi,neg_mul]
  have hhi : (∑j ∈ Finset.range (D-s),f (rotate D s a (s+j))*z^(s+j))=
      ∑j ∈ Finset.range (D-s),f (a j)*z^(s+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [rotate_high D s (s+j) a (by omega),Nat.add_sub_cancel_left]
  have hmulLo : z^s*(∑j ∈ Finset.range (D-s),f (a j)*z^j)=
      ∑j ∈ Finset.range (D-s),f (a j)*z^(s+j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  have hmulHi : z^s*(∑j ∈ Finset.range s,f (a ((D-s)+j))*z^((D-s)+j))=
      -(∑j ∈ Finset.range s,f (a ((D-s)+j))*z^j) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      _ = f (a ((D-s)+j))*(z^s*z^((D-s)+j)) := by ring
      _ = f (a ((D-s)+j))*(z^D*z^j) := by
        rw [← pow_add,show s+((D-s)+j)=D+j by omega,pow_add]
      _ = _ := by rw [hz]; ring
  change (∑j ∈ Finset.range D,f (rotate D s a j)*z^j)=z^s*(∑j ∈ Finset.range D,f (a j)*z^j)
  rw [hr,ho,hlo,hhi,mul_add,hmulLo,hmulHi]
  ring

end NLARootQuotientFFTSignedRotation
end
