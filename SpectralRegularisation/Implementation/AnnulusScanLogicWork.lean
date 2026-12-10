module

/- Mathematical invariants for the charged linear annulus scan. -/
public import SpectralRegularisation.Implementation.AnnulusIntervalWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanLogic
open NLAAnnulusNumerics NLAAnnulusSeparation NLAAnnulusInterval NLARootRadiusNumerics

theorem inner_step (m j : ℕ) (eta : ℝ) :
    inner m j eta*psi m^3=inner m (j+1) eta := by
  dsimp [NLAAnnulusInterval.inner]
  rw [mul_assoc,←pow_add]
  congr 2

theorem outer_step (m j : ℕ) (eta : ℝ) :
    outer m j eta*psi m^3=outer m (j+1) eta := by
  dsimp [outer]
  rw [mul_assoc,←pow_add]
  congr 2

theorem inner_strict_step {m j : ℕ} (hm : 2 ≤ m) {eta : ℝ} (he : 0<eta) :
    inner m j eta < inner m (j+1) eta := by
  have hp : 1<psi m := one_lt_psi (by omega)
  have h3 : 1<psi m^3 := one_lt_pow₀ hp (by decide : (3:ℕ)≠0)
  rw [←inner_step]
  have hInner : 0 < inner m j eta := by dsimp [NLAAnnulusInterval.inner];positivity
  nlinarith

theorem hit_upper_before_next {m j : ℕ} (hm : 2 ≤ m) {eta L U : ℝ} (he : 0<eta)
    (hWidth : U ≤ (1+relativeRadiusError m)*eta ∨ U ≤ (1+4*relativeRadiusError m)*L)
    (hL : L ≤ outer m j eta) : U < inner m (j+1) eta := by
  rcases hWidth with hZero|hWidth
  · exact hZero.trans_lt (zero_enclosure_below_annuli hm he)
  · have hb : 0 ≤ 1+4*relativeRadiusError m := by unfold relativeRadiusError;positivity
    have hpos : 0<outer m j eta := by
      dsimp [outer]
      exact mul_pos (by positivity) (pow_pos (psi_positive (by omega)) _)
    exact hWidth.trans_lt ((mul_le_mul_of_nonneg_left hL hb).trans_lt
      ((mul_lt_mul_of_pos_right (psi_squared_gap hm) hpos).trans_le
        (geometric_gap hm (Nat.lt_succ_self j) he)))

theorem before_after_skip {m i j : ℕ} (L U : Fin m → ℝ) {eta : ℝ} (hi : i<m)
    (hBefore : ∀ t : Fin m, t.val < i → U t < inner m j eta)
    (hSkip : U ⟨i,hi⟩ < inner m j eta) :
    ∀ t : Fin m, t.val < i+1 → U t < inner m j eta := by
  intro t ht
  by_cases hti : t.val < i
  · exact hBefore t hti
  · have hEq : t=⟨i,hi⟩ := Fin.ext (show t.val=i from by omega)
    simpa only [hEq] using hSkip

theorem before_after_hit {m i j : ℕ} (hm : 2 ≤ m) {eta : ℝ} (he : 0<eta)
    (L U : Fin m → ℝ) (hi : i<m)
    (hBefore : ∀ t : Fin m, t.val < i → U t < inner m j eta)
    (hWidth : U ⟨i,hi⟩ ≤ (1+relativeRadiusError m)*eta ∨
      U ⟨i,hi⟩ ≤ (1+4*relativeRadiusError m)*L ⟨i,hi⟩)
    (hL : L ⟨i,hi⟩ ≤ outer m j eta) :
    ∀ t : Fin m, t.val < i+1 → U t < inner m (j+1) eta := by
  intro t ht
  by_cases hti : t.val < i
  · exact (hBefore t hti).trans (inner_strict_step hm he)
  · have hEq : t=⟨i,hi⟩ := Fin.ext (show t.val=i from by omega)
    rw [hEq]
    exact hit_upper_before_next hm he hWidth hL

theorem after_of_monotone {m i j : ℕ} (L : Fin m → ℝ) {eta : ℝ} (hi : i<m)
    (hMono : Monotone L) (hL : outer m j eta<L ⟨i,hi⟩) :
    ∀ t : Fin m, i ≤ t.val → outer m j eta<L t := by
  intro t ht
  exact hL.trans_le (hMono (show (⟨i,hi⟩:Fin m) ≤ t from ht))

end NLAAnnulusScanLogic
end
