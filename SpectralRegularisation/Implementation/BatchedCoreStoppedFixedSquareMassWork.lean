module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedPowerMassWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedFixedSquareMass
open NLABatchedCoreStoppedGridClock NLABatchedCoreStoppedPowerMass NLABatchedCoreStoppedSquareRate

def logFactor (n : ℕ) : ℝ := ((Nat.clog 2 (n+2):ℝ)+8)^2

theorem logFactor_mono (H n : ℕ) (hn : H ≤ n) : logFactor H ≤ logFactor n := by
  have hc:=Nat.clog_mono_right 2 (Nat.add_le_add_right hn 2)
  have hc' : (Nat.clog 2 (H+2):ℝ) ≤ Nat.clog 2 (n+2) := by exact_mod_cast hc
  have h0 : (0:ℝ) ≤ Nat.clog 2 (H+2) := Nat.cast_nonneg _
  have h1 : (0:ℝ) ≤ Nat.clog 2 (n+2) := Nat.cast_nonneg _
  dsimp only [logFactor]
  nlinarith only [hc',h0,h1]

theorem fixed_square_mass (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ omega C : ℝ,2<omega ∧ omega<(119/50:ℝ) ∧ 0<C ∧
      ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
        (squareBudget (2^16) q R g H:ℝ) ≤ C*logFactor n*
          ((g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))) := by
  obtain ⟨omega,C,hOmega,hOmegaP,hC,hSquare⟩:=squareBudget_separated 16 q R (by decide) hq hRank hGap
  refine ⟨omega,32*C,hOmega,hOmegaP,by positivity,?_⟩
  intro g H n G hg hH hMass hCap
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm' : (g:ℝ)*(H:ℝ) ≤ n := by exact_mod_cast hMass
  have hCap' : (g:ℝ) ≤ G := by exact_mod_cast hCap
  have he:=separated_mass (g:ℝ) (H:ℝ) (n:ℝ) (G:ℝ)
    (NLAPolynomialClientRuntime.exponent 16) omega hg' hH' hm' hCap'
      (NLAPolynomialClientRuntime.exponent_ge_one 16)
      (by norm_num [NLAPolynomialClientRuntime.exponent]) hOmega.le
  have hExponent : NLAPolynomialClientRuntime.exponent 16-1=(1/16:ℝ) := by
    norm_num [NLAPolynomialClientRuntime.exponent]
  rw [hExponent] at he
  have hb:=hSquare g H hg hH
  rw [Nat.max_eq_right (show 1 ≤ g by omega)] at hb
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hb
  have hHn : H ≤ n := by
    have h:=Nat.mul_le_mul_right H (show 1 ≤ g by omega)
    omega
  have hf:=logFactor_mono H n hHn
  have hn : 0<n := lt_of_lt_of_le hH hHn
  have hG : 0<G := lt_of_lt_of_le hg hCap
  have hF0 : 0 ≤ logFactor H := by dsimp only [logFactor];positivity
  have hExtra : 0 ≤ 32*(g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2)) := by positivity
  calc
    _ ≤ C*logFactor H*
        (((g:ℝ)*(g:ℝ)+1)*((H:ℝ)+2)^NLAPolynomialClientRuntime.exponent 16+
          ((H:ℝ)+2)*(g:ℝ)^omega) := hb
    _ ≤ C*logFactor H*(32*(g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (le_of_lt hC) hF0)
    _ ≤ C*logFactor n*(32*(g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (le_of_lt hC)) hExtra
    _ = _ := by ring

theorem exists_fixed_square_mass :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,2 ≤ q ∧ q*q ≤ R ∧
      ∃ omega C : ℝ,2<omega ∧ omega<(119/50:ℝ) ∧ 0<C ∧
        ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
          (squareBudget (2^16) q R g H:ℝ) ≤ C*logFactor n*
            ((g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))) := by
  obtain ⟨q,R,hq,hRank,hGap,⟨scheme⟩⟩:=NLAFastRationalScheme.exists_fast_rational_scheme
  have hR : q*q ≤ R := by simpa only [pow_two] using hRank
  obtain ⟨omega,C,hOmega,hOmegaP,hC,hBound⟩:=fixed_square_mass q R hq hR hGap
  exact ⟨q,R,scheme,hq,hR,omega,C,hOmega,hOmegaP,hC,hBound⟩

end NLABatchedCoreStoppedFixedSquareMass
