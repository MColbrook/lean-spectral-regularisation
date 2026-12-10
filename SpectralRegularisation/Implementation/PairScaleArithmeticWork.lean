module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPairScaleArithmetic

def scale (a b d e : ℝ) : ℝ:=max (max |a| |b|) (max |d| |e|)
def energy (a b d e : ℝ) : ℝ:=a^2+b^2+d^2+e^2
def normalizedEnergy (a b d e : ℝ) : ℝ:=
  energy (a/scale a b d e) (b/scale a b d e) (d/scale a b d e) (e/scale a b d e)

theorem scale_nonnegative (a b d e : ℝ) : 0≤scale a b d e :=
  (abs_nonneg a).trans
    ((le_max_left |a| |b|).trans (le_max_left (max |a| |b|) (max |d| |e|)))

theorem scale_zero_iff (a b d e : ℝ) :
    scale a b d e=0 ↔ a=0 ∧ b=0 ∧ d=0 ∧ e=0 := by
  have ha : |a|≤scale a b d e :=
    (le_max_left |a| |b|).trans (le_max_left _ _)
  have hb : |b|≤scale a b d e :=
    (le_max_right |a| |b|).trans (le_max_left _ _)
  have hd : |d|≤scale a b d e :=
    (le_max_left |d| |e|).trans (le_max_right _ _)
  have he : |e|≤scale a b d e :=
    (le_max_right |d| |e|).trans (le_max_right _ _)
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg a))
    · exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg b))
    · exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg d))
    · exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg e))
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [scale]

theorem normalized_bounds (a b d e : ℝ) (hc : 0 < scale a b d e) :
    1≤normalizedEnergy a b d e ∧ normalizedEnergy a b d e≤4 := by
  let c:=scale a b d e
  have ha : |a|≤c := (le_max_left |a| |b|).trans (le_max_left _ _)
  have hb : |b|≤c := (le_max_right |a| |b|).trans (le_max_left _ _)
  have hd : |d|≤c := (le_max_left |d| |e|).trans (le_max_right _ _)
  have he : |e|≤c := (le_max_right |d| |e|).trans (le_max_right _ _)
  have hsq : ∀x:ℝ, |x|≤c → (x/c)^2≤1 := by
    intro x hx
    have hu : |x/c|≤1 := by
      rw [abs_div,abs_of_pos hc]
      exact (div_le_iff₀ hc).mpr (by simpa using hx)
    have hm : 0≤(1-|x/c|)*(1+|x/c|) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    nlinarith [sq_abs (x/c)]
  have hunit : ∀x:ℝ, c=|x| → (x/c)^2=1 := by
    intro x hx
    rw [div_pow,←sq_abs x,←hx]
    exact div_self (pow_ne_zero 2 (ne_of_gt hc))
  have hmax : ∀x y:ℝ,max x y=x ∨ max x y=y := by
    intro x y
    rcases le_total x y with h|h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  have hchoice : c=|a| ∨ c=|b| ∨ c=|d| ∨ c=|e| := by
    dsimp only [c,scale]
    rcases hmax (max |a| |b|) (max |d| |e|) with h|h
    · rw [h]
      rcases hmax |a| |b| with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [h]
      rcases hmax |d| |e| with h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  change 1≤(a/c)^2+(b/c)^2+(d/c)^2+(e/c)^2 ∧
    (a/c)^2+(b/c)^2+(d/c)^2+(e/c)^2≤4
  constructor
  · rcases hchoice with h|h|h|h
    · nlinarith only [hunit a h,sq_nonneg (b/c),sq_nonneg (d/c),sq_nonneg (e/c)]
    · nlinarith only [hunit b h,sq_nonneg (a/c),sq_nonneg (d/c),sq_nonneg (e/c)]
    · nlinarith only [hunit d h,sq_nonneg (a/c),sq_nonneg (b/c),sq_nonneg (e/c)]
    · nlinarith only [hunit e h,sq_nonneg (a/c),sq_nonneg (b/c),sq_nonneg (d/c)]
  · nlinarith only [hsq a ha,hsq b hb,hsq d hd,hsq e he]

theorem energy_identity (a b d e : ℝ) :
    energy a b d e=(scale a b d e)^2*normalizedEnergy a b d e := by
  by_cases hc : scale a b d e=0
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=(scale_zero_iff a b d e).mp hc
    norm_num [scale,energy,normalizedEnergy]
  · unfold normalizedEnergy energy
    field_simp
    <;> ring


theorem grouped_spec (a b d e : ℝ)
    (hc : 0 < max (max |a| |b|) (max |d| |e|)) :
    let c:=max (max |a| |b|) (max |d| |e|)
    let q:=((a/c)^2+(b/c)^2)+((d/c)^2+(e/c)^2)
    1≤q ∧ q≤4 ∧ (a^2+b^2)+(d^2+e^2)=c^2*q := by
  let c:=max (max |a| |b|) (max |d| |e|)
  let q:=((a/c)^2+(b/c)^2)+((d/c)^2+(e/c)^2)
  change 1≤q ∧ q≤4 ∧ (a^2+b^2)+(d^2+e^2)=c^2*q
  have hb:=normalized_bounds a b d e hc
  have hi:=energy_identity a b d e
  have hq : normalizedEnergy a b d e=q := by
    dsimp only [normalizedEnergy,energy,q,c,scale]
    ring
  have ho : energy a b d e=(a^2+b^2)+(d^2+e^2) := by
    unfold energy
    ring
  rw [hq] at hb
  rw [ho,hq] at hi
  exact ⟨hb.1,hb.2,hi⟩

end NLAPairScaleArithmetic
