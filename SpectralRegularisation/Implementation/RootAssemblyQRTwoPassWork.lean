module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open ContinuousLinearMap
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The two packed products in one pass have independent vector errors.
The returned residual is the exact subtraction of the computed second product. -/
theorem one_pass (Q : U →L[ℂ] V) (T : V →L[ℂ] U) {e h : ℝ}
    (he : 0≤e) (small : e≤1) (hQ : ‖Q‖≤2) (hT : ‖T‖≤2)
    (gram : ∀ a:U, ‖a-T (Q a)‖≤e*‖a‖)
    (contract : ∀ x:V, ‖x-Q (T x)‖≤‖x‖)
    (x:V) (a:U) (y:V) (first : ‖a-T x‖≤h) (second : ‖y-Q a‖≤h) :
    ‖a‖≤‖T x‖+h ∧ ‖x-y‖≤‖x‖+3*h ∧ ‖T (x-y)‖≤e*‖T x‖+4*h :=by
  have h0:0≤h:=(norm_nonneg _).trans first
  have ac:‖a‖≤‖T x‖+h:=by
    have t:=norm_add_le (a-T x) (T x)
    rw [sub_add_cancel] at t
    linarith only [t,first]
  have qerr:‖Q (T x-a)‖≤2*h:=by
    calc
      _ ≤ ‖Q‖*‖T x-a‖:=Q.le_opNorm _
      _ ≤ 2*‖T x-a‖:=mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      _ ≤ 2*h:=by rw [norm_sub_rev];gcongr
  have terr:‖T (Q a-y)‖≤2*h:=by
    calc
      _ ≤ ‖T‖*‖Q a-y‖:=T.le_opNorm _
      _ ≤ 2*‖Q a-y‖:=mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ ≤ 2*h:=by rw [norm_sub_rev];gcongr
  have er:‖Q a-y‖≤h:=by rwa [norm_sub_rev]
  have ea:‖T x-a‖≤h:=by rwa [norm_sub_rev]
  refine ⟨ac,?_,?_⟩
  · have ident:x-y=(x-Q (T x))+Q (T x-a)+(Q a-y):=by rw [map_sub];abel
    rw [ident]
    calc
      _ ≤ ‖x-Q (T x)‖+‖Q (T x-a)‖+‖Q a-y‖:=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _:=by linarith only [contract x,qerr,er]
  · have ident:T (x-y)=(a-T (Q a))+(T x-a)+T (Q a-y):=by simp only [map_sub];abel
    rw [ident]
    calc
      _ ≤ ‖a-T (Q a)‖+‖T x-a‖+‖T (Q a-y)‖:=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _:=by
        have eg:=(gram a).trans (mul_le_mul_of_nonneg_left ac he)
        have eh:=mul_le_mul_of_nonneg_right small h0
        nlinarith only [eg,terr,ea,eh]

/-- In the second pass the Gram defect acts on the first-pass residual,
giving a squared Gram-error term with explicit numerical constants. -/
theorem two_pass (Q : U →L[ℂ] V) (T : V →L[ℂ] U) {e h:ℝ}
    (he:0≤e) (sm:e≤1/16) (hm:h≤1/16) (hQ:‖Q‖≤5/4) (hT:‖T‖≤5/4)
    (gram:∀ a:U, ‖a-T (Q a)‖≤e*‖a‖) (contract:∀ x:V, ‖x-Q (T x)‖≤‖x‖)
    (x:V) (a₁ a₂:U) (y₁ y₂:V) (xcap:‖x‖≤2)
    (a1:‖a₁-T x‖≤h) (y1:‖y₁-Q a₁‖≤h)
    (a2:‖a₂-T (x-y₁)‖≤h) (y2:‖y₂-Q a₂‖≤h) :
    ‖a₁‖<4 ∧ ‖x-y₁‖<4 ∧ ‖a₂‖<4 ∧ ‖x-y₁-y₂‖<4 ∧
    ‖T (x-y₁-y₂)‖≤4*e^2+5*h ∧ ‖Q (a₁+a₂)+(x-y₁-y₂)-x‖≤2*h:=by
  have h0:0≤h:=(norm_nonneg _).trans a1
  have e1:e≤1:=by linarith only [sm]
  have Q2:‖Q‖≤2:=by linarith only [hQ]
  have T2:‖T‖≤2:=by linarith only [hT]
  obtain ⟨ca,u1,t1⟩:=one_pass Q T he e1 Q2 T2 gram contract x a₁ y₁ a1 y1
  obtain ⟨cb,u2,t2⟩:=one_pass Q T he e1 Q2 T2 gram contract (x-y₁) a₂ y₂ a2 y2
  have init:‖T x‖≤(5/4:ℝ)*2:=(T.le_opNorm x).trans (mul_le_mul hT xcap (norm_nonneg x) (by norm_num))
  have tu:‖T (x-y₁)‖≤(5/4:ℝ)*(‖x‖+3*h):=(T.le_opNorm _).trans (mul_le_mul hT u1 (norm_nonneg _) (by norm_num))
  refine ⟨by linarith only [ca,init,hm],by linarith only [u1,hm,xcap],by linarith only [cb,tu,hm,xcap],
    by linarith only [u1,u2,hm,xcap],?_,?_⟩
  · have start:‖T x‖≤4:=by linarith only [init]
    have sub:=t1.trans (add_le_add_left (mul_le_mul_of_nonneg_left start he) _)
    have twice:=t2.trans (add_le_add_left (mul_le_mul_of_nonneg_left sub he) _)
    have eh:=mul_le_mul_of_nonneg_right sm h0
    nlinarith only [twice,eh,h0]
  · have ident:Q (a₁+a₂)+(x-y₁-y₂)-x=(Q a₁-y₁)+(Q a₂-y₂):=by rw [map_add];abel
    rw [ident]
    have b1:‖Q a₁-y₁‖≤h:=by rwa [norm_sub_rev]
    have b2:‖Q a₂-y₂‖≤h:=by rwa [norm_sub_rev]
    exact (norm_add_le _ _).trans (by linarith only [b1,b2])
end NLARootMixedQR
end
