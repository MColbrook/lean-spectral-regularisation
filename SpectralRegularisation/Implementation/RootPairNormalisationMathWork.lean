module

public import SpectralRegularisation.Implementation.PairScaleArithmeticWork
public import SpectralRegularisation.Implementation.RootPositiveSquareBisectionWork

@[expose] public section

/-! Pure description of the radius computed by the ordinary pair frontend.
Imported scale/bisection mathematics is used with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open NLARootPositiveSquareBisection

def pairScale (a b d e : ℝ) : ℝ := max (max |a| |b|) (max |d| |e|)

def pairQ (a b d e : ℝ) : ℝ :=
  ((a/pairScale a b d e)^2+(b/pairScale a b d e)^2)+
  ((d/pairScale a b d e)^2+(e/pairScale a b d e)^2)

def pairRadius (a b d e : ℝ) (bits : ℕ) : ℝ :=
  if pairScale a b d e=0 then 0 else
    pairScale a b d e*(bounds (pairQ a b d e) bits).2

theorem pairRadius_spec (a b d e : ℝ) (bits : ℕ) :
    0 ≤ pairRadius a b d e bits ∧
    (pairRadius a b d e bits=0 ↔ a=0 ∧ b=0 ∧ d=0 ∧ e=0) ∧
    (a^2+b^2)+(d^2+e^2) ≤ (pairRadius a b d e bits)^2 ∧
    (pairRadius a b d e bits)^2 ≤ (1+2*(1/2)^bits)^2*((a^2+b^2)+(d^2+e^2)) := by
  by_cases hc : pairScale a b d e=0
  · have hz : a=0 ∧ b=0 ∧ d=0 ∧ e=0 :=
      (NLAPairScaleArithmetic.scale_zero_iff a b d e).mp hc
    obtain ⟨ha,hb,hd,he⟩:=hz
    subst a; subst b; subst d; subst e
    norm_num [pairRadius,pairScale]
  · have hnn : 0 ≤ pairScale a b d e := NLAPairScaleArithmetic.scale_nonnegative a b d e
    have hp : 0 < pairScale a b d e := lt_of_le_of_ne hnn (Ne.symm hc)
    obtain ⟨hlo,hhi,hEnergy⟩:=NLAPairScaleArithmetic.grouped_spec a b d e hp
    have hEnergy' : (a^2+b^2)+(d^2+e^2)=(pairScale a b d e)^2*pairQ a b d e := hEnergy
    have hs:=scaled_bounds (pairQ a b d e) (pairScale a b d e) hlo hhi hp bits
    simp only [pairRadius,if_neg hc]
    refine ⟨le_of_lt hs.1,?_,?_,?_⟩
    · constructor
      · intro hz
        exact False.elim ((ne_of_gt hs.1) hz)
      · intro hz
        have hz' : pairScale a b d e=0 := (NLAPairScaleArithmetic.scale_zero_iff a b d e).mpr hz
        exact False.elim (hc hz')
    · calc
        _ = (pairScale a b d e)^2*pairQ a b d e := hEnergy'
        _ ≤ _ := hs.2.1
    · calc
        _ ≤ (1+2*(1/2)^bits)^2*((pairScale a b d e)^2*pairQ a b d e) := hs.2.2
        _ = _ := by rw [← hEnergy']

end NLARootPairNormalisation
end
