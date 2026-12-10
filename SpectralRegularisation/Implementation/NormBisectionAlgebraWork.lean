module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLANormBisectionAlgebra

def halfStep (x : ℝ) (b : ℝ×ℝ) : ℝ×ℝ :=
  let midpoint:=(b.1+b.2)/2
  if midpoint^2<x then (midpoint,b.2) else (b.1,midpoint)

structure Bracket (t : ℝ) (b : ℝ×ℝ) : Prop where
  lowerNonneg : 0 ≤ b.1
  lower : b.1 ≤ t
  upper : t ≤ b.2

def threeSteps (x d : ℝ) : ℝ×ℝ := halfStep x (halfStep x (halfStep x (d/2,d)))

theorem halfStep_bracket (x t : ℝ) (b : ℝ×ℝ) (h : Bracket t b) (hsq : t^2=x) :
    Bracket t (halfStep x b) := by
  have ht : 0 ≤ t:=h.lowerNonneg.trans h.lower
  have hm : 0 ≤ (b.1+b.2)/2 := by linarith [h.lowerNonneg,h.lower,h.upper]
  dsimp only [halfStep]
  split_ifs with hmid
  · exact ⟨hm,by nlinarith,h.upper⟩
  · exact ⟨h.lowerNonneg,h.lower,by push_neg at hmid;nlinarith⟩

theorem halfStep_width (x : ℝ) (b : ℝ×ℝ) :
    (halfStep x b).2-(halfStep x b).1=(b.2-b.1)/2 := by
  dsimp only [halfStep]
  split_ifs <;> simp only [Prod.fst,Prod.snd] <;> ring

theorem threeSteps_width (x d : ℝ) : (threeSteps x d).2-(threeSteps x d).1=d/16 := by
  unfold threeSteps
  rw [halfStep_width,halfStep_width,halfStep_width]
  ring

theorem threeSteps_bounds (x t d : ℝ) (ht : 0<t) (hd : 0<d) (hsq : t^2=x)
    (hLower : x ≤ d^2) (hUpper : d^2 ≤ 4*x) :
    0<(threeSteps x d).2 ∧ t ≤ (threeSteps x d).2 ∧ (threeSteps x d).2 ≤ (9/8:ℝ)*t := by
  have h0 : Bracket t (d/2,d) := ⟨by positivity,by nlinarith,by nlinarith⟩
  have h1:=halfStep_bracket x t (d/2,d) h0 hsq
  have h2:=halfStep_bracket x t _ h1 hsq
  have h3 : Bracket t (threeSteps x d):=halfStep_bracket x t _ h2 hsq
  have hw:=threeSteps_width x d
  have hdCap : d ≤ 2*t := by nlinarith
  exact ⟨ht.trans_le h3.upper,h3.upper,by nlinarith [h3.lower]⟩

theorem threeSteps_squared (x t d : ℝ) (ht : 0<t) (hd : 0<d) (hsq : t^2=x)
    (hLower : x ≤ d^2) (hUpper : d^2 ≤ 4*x) :
    x ≤ (threeSteps x d).2^2 ∧ (threeSteps x d).2^2 ≤ (81/64:ℝ)*x := by
  obtain ⟨hu,hl,hb⟩:=threeSteps_bounds x t d ht hd hsq hLower hUpper
  have hl2:=pow_le_pow_left₀ ht.le hl 2
  have hb2:=pow_le_pow_left₀ hu.le hb 2
  constructor <;> nlinarith

end NLANormBisectionAlgebra
