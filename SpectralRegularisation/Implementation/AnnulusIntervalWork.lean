module

/- Interval combinatorics and midpoint margins for the separating-annulus search.
   No cardinality or radius bound is used as an executable primitive. -/
public import SpectralRegularisation.Implementation.AnnulusSeparationWork

@[expose] public section

noncomputable section
namespace NLAAnnulusInterval
open NLAAnnulusNumerics NLAAnnulusSeparation

def inner (m j : ℕ) (eta : ℝ) : ℝ := 2*eta*psi m^(3*j)
def outer (m j : ℕ) (eta : ℝ) : ℝ := 2*eta*psi m^(3*j+1)
def meets (L U a b : ℝ) : Prop := L ≤ b ∧ a ≤ U

theorem geometric_gap {m j k : ℕ} (hm : 2 ≤ m) (hjk : j < k)
    {eta : ℝ} (he : 0 < eta) : psi m^2*outer m j eta ≤ inner m k eta := by
  have hp : 1 ≤ psi m := le_of_lt (one_lt_psi (by omega))
  have hn : 3*j+1+2 ≤ 3*k := by omega
  have hPow : psi m^(3*j+1+2) ≤ psi m^(3*k) := pow_le_pow_right₀ hp hn
  have h := mul_le_mul_of_nonneg_left hPow (by positivity : (0:ℝ) ≤ 2*eta)
  dsimp [outer,inner]
  calc
    psi m^2*(2*eta*psi m^(3*j+1)) = 2*eta*psi m^(3*j+1+2) := by rw [pow_add];ring
    _ ≤ 2*eta*psi m^(3*k) := h

theorem interval_cannot_hit_two {beta L U a b c d : ℝ}
    (hbeta : 0 ≤ beta) (hWidth : U ≤ beta*L) (hGap : beta*b < c)
    (hFirst : meets L U a b) (hSecond : meets L U c d) : False := by
  dsimp [meets] at hFirst hSecond
  have h := mul_le_mul_of_nonneg_left hFirst.1 hbeta
  linarith

theorem enclosure_hits_at_most_one {m j k : ℕ} (hm : 2 ≤ m)
    {eta L U : ℝ} (he : 0 < eta)
    (hWidth : U ≤ (1+4*NLARootRadiusNumerics.relativeRadiusError m)*L)
    (hj : meets L U (inner m j eta) (outer m j eta))
    (hk : meets L U (inner m k eta) (outer m k eta)) : j=k := by
  have hb : 0 ≤ 1+4*NLARootRadiusNumerics.relativeRadiusError m := by
    unfold NLARootRadiusNumerics.relativeRadiusError
    positivity
  have hpos (i : ℕ) : 0 < outer m i eta := by
    dsimp [outer]
    exact mul_pos (by positivity) (pow_pos (psi_positive (by omega)) _)
  have exclude (i t : ℕ) (hit : meets L U (inner m i eta) (outer m i eta))
      (htt : meets L U (inner m t eta) (outer m t eta)) (hlt : i<t) : False := by
    have hGap : (1+4*NLARootRadiusNumerics.relativeRadiusError m)*outer m i eta < inner m t eta :=
      (mul_lt_mul_of_pos_right (psi_squared_gap hm) (hpos i)).trans_le (geometric_gap hm hlt he)
    exact interval_cannot_hit_two hb hWidth hGap hit htt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact exclude j k hj hk h
  · exact exclude k j hk hj h

theorem pigeonhole_empty_annulus (m : ℕ) (hit : Fin m → Fin (m+1) → Prop)
    (hUnique : ∀ i j k, hit i j → hit i k → j=k) :
    ∃ j, ∀ i, ¬hit i j := by
  classical
  by_contra h
  have hAll : ∀ j, ∃ i, hit i j := by simpa only [not_exists,not_forall,not_not] using h
  let f : Fin (m+1) → Fin m := fun j => Classical.choose (hAll j)
  have hf : Function.Injective f := by
    intro j k hEq
    have hj : hit (f j) j := Classical.choose_spec (hAll j)
    have hk : hit (f k) k := Classical.choose_spec (hAll k)
    rw [←hEq] at hk
    exact hUnique (f j) j k hj hk
  have hCard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hCard
  omega

theorem empty_geometric_annulus {m : ℕ} (hm : 2 ≤ m) {eta : ℝ} (he : 0 < eta)
    (L U : Fin m → ℝ)
    (hWidth : ∀ i, U i ≤ (1+4*NLARootRadiusNumerics.relativeRadiusError m)*L i) :
    ∃ j : Fin (m+1), ∀ i : Fin m,
      ¬meets (L i) (U i) (inner m j.val eta) (outer m j.val eta) := by
  apply pigeonhole_empty_annulus
  intro i j k hj hk
  apply Fin.ext
  exact enclosure_hits_at_most_one hm he (hWidth i) hj hk

theorem midpoint_margins {t a b : ℝ} (ht : 1<t) (hab : t*a ≤ b) :
    a ≤ (1-(t-1)/(t+1))*((a+b)/2) ∧
    (1+(t-1)/(t+1))*((a+b)/2) ≤ b := by
  have hd : 0<t+1 := by linarith
  have hLo : (1-(t-1)/(t+1))*((a+b)/2) = (a+b)/(t+1) := by
    field_simp
    ring
  have hHi : (1+(t-1)/(t+1))*((a+b)/2) = t*(a+b)/(t+1) := by
    field_simp
    ring
  rw [hLo,hHi]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    nlinarith

end NLAAnnulusInterval
end
