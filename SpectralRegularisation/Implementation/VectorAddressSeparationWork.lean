module

public import SpectralRegularisation

@[expose] public section

set_option autoImplicit false
namespace NLAVectorAddressSeparation

theorem strided_words_ne (base stride i j u v : ℕ)
    (hStride : 2≤ stride) (hij : i≠j) (hu : u<2) (hv : v<2) :
    base+stride*i+u≠base+stride*j+v := by
  intro he
  rcases lt_or_gt_of_ne hij with h|h
  · have hm:=Nat.mul_le_mul_left stride (show i+1≤ j by omega)
    nlinarith only [hm,hStride,hu,hv,he]
  · have hm:=Nat.mul_le_mul_left stride (show j+1≤ i by omega)
    nlinarith only [hm,hStride,hu,hv,he]

theorem row_indices_ne (n p q i j : ℕ) (hpq : p≠q) (hi : i< n) (hj : j< n) :
    n*p+i≠n*q+j := by
  intro he
  rcases lt_or_gt_of_ne hpq with h|h
  · have hm:=Nat.mul_le_mul_left n (show p+1≤ q by omega)
    nlinarith only [hm,hi,hj,he]
  · have hm:=Nat.mul_le_mul_left n (show q+1≤ p by omega)
    nlinarith only [hm,hi,hj,he]

theorem row_words_ne (base n p q i j u v : ℕ) (hpq : p≠q)
    (hi : i< n) (hj : j< n) (hu : u<2) (hv : v<2) :
    base+2*(n*p+i)+u≠base+2*(n*q+j)+v :=
  strided_words_ne base 2 (n*p+i) (n*q+j) u v (by decide)
    (row_indices_ne n p q i j hpq hi hj) hu hv

theorem column_words_ne (base n p q i j u v : ℕ) (hp : p< n) (hq : q< n)
    (hpq : p≠q) (hu : u<2) (hv : v<2) :
    base+2*(n*i+p)+u≠base+2*(n*j+q)+v := by
  apply strided_words_ne base 2 (n*i+p) (n*j+q) u v (by decide) _ hu hv
  intro he
  have hm:=congrArg (fun x : ℕ=>x%n) he
  simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] at hm
  exact hpq hm

end NLAVectorAddressSeparation
