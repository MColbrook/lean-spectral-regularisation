module

public import SpectralRegularisation.Implementation.QuotientFFTButterflyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStockham
open NLAQuotientFFTButterfly NLAQuotientFFTOrthogonality
variable {R : Type*} [CommRing R]

def Invariant (s g : ℕ) (w : R) (a x : ℕ → R) : Prop :=
  ∀t,t < g → ∀j,j < 2^s →
    x (t*(2^s)+j)=fastTransform s (w^g) (fun i=>a (t+g*i)) j

theorem initial_invariant (g : ℕ) (w : R) (a : ℕ → R) : Invariant 0 g w a a := by
  intro t ht j hj
  have hj0 : j=0:=by simpa using hj
  subst j
  simp [fastTransform]

/-- A Stockham pass reads paired vectors from the two input halves and
writes adjacent butterfly outputs. The next stage needs no bit reversal. -/
theorem stage_invariant (s g : ℕ) (w : R) (a x y : ℕ → R)
    (hx : Invariant s (2*g) w a x)
    (hlo : ∀t,t < g → ∀j,j < 2^s →
      y (t*(2*(2^s))+j)=x (t*(2^s)+j)+(w^g)^j*x ((t+g)*(2^s)+j))
    (hhi : ∀t,t < g → ∀j,j < 2^s →
      y (t*(2*(2^s))+j+2^s)=x (t*(2^s)+j)-(w^g)^j*x ((t+g)*(2^s)+j)) :
    Invariant (s+1) g w a y := by
  have hroot : (w^g)^2=w^(2*g):=by rw [←pow_mul];congr 1;ring
  intro t ht j hj
  have hte : t < 2*g:=by omega
  have hto : t+g < 2*g:=by omega
  have heven : (fun i=>a (t+g*(2*i)))=(fun i=>a (t+(2*g)*i)) := by
    funext i
    congr 1
    ring
  have hodd : (fun i=>a (t+g*(2*i+1)))=(fun i=>a ((t+g)+(2*g)*i)) := by
    funext i
    congr 1
    ring
  have hlen : 2^(s+1)=2*(2^s):=by rw [pow_succ];omega
  change y (t*(2^(s+1))+j)=_
  rw [fastTransform,hroot,heven,hodd,hlen]
  by_cases hlow : j < 2^s
  · rw [ite_eq_left hlow,hlo t ht j hlow,hx t hte j hlow,hx (t+g) hto j hlow]
  · have hr : j-2^s < 2^s:=by rw [hlen] at hj;omega
    have hi : t*(2*(2^s))+j=t*(2*(2^s))+(j-2^s)+2^s:=by omega
    rw [ite_eq_right hlow,hi,hhi t ht _ hr,hx t hte _ hr,hx (t+g) hto _ hr]

theorem final_invariant (s : ℕ) (w : R) (a x : ℕ → R)
    (hx : Invariant s 1 w a x) (j : ℕ) (hj : j < 2^s) :
    x j=fastTransform s w a j := by
  simpa only [zero_mul,zero_add,pow_one,one_mul] using hx 0 (by omega) j hj

theorem final_transform (s : ℕ) (w : R) (a x : ℕ → R)
    (hw : 0 < s → w^(2^(s-1))= -1) (hx : Invariant s 1 w a x)
    (j : ℕ) (hj : j < 2^s) : x j=transform (2^s) w a j := by
  rw [final_invariant s w a x hx j hj,fastTransform_eq s w hw a j hj]

theorem twiddle_lt (D step g M j : ℕ) (hD : step*(g*M)=D) (hD0 : 0 < D)
    (hj : j < M) : step*(g*j) < D := by
  have hp : 0 < step*(g*M):=by omega
  have hs : 0 < step:=by
    by_contra h
    have hzero : step=0:=by omega
    rw [hzero,zero_mul] at hp
    omega
  have hg : 0 < g:=by
    by_contra h
    have hzero : g=0:=by omega
    rw [hzero,zero_mul,mul_zero] at hp
    omega
  have hgj:=Nat.mul_lt_mul_of_pos_left hj hg
  have hall:=Nat.mul_lt_mul_of_pos_left hgj hs
  omega

end NLAQuotientFFTStockham
