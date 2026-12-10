module

public import SpectralRegularisation

@[expose] public section

/-! Cost algebra for a proposed exact negacyclic quotient-FFT backend.
This is a conditional recurrence theorem, not an implemented multiplication
program. A physical instruction-count recurrence must be proved separately. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTComplexity

theorem half_cubic_contraction (g : ℕ) (hg : 4≤g) :
    32*((g+1)/2)^3≤7*g^3 := by
  rcases Nat.mod_two_eq_zero_or_one g with hm|hm
  · have he : g=2*(g/2) := by omega
    have hc : (g+1)/2=g/2 := by omega
    rw [hc]
    conv_rhs => rw [he]
    nlinarith [Nat.zero_le ((g/2)^3)]
  · have he : g=2*(g/2)+1 := by omega
    have hc : (g+1)/2=g/2+1 := by omega
    have ha : 2≤g/2 := by omega
    have ht : g/2=(g/2-2)+2 := by omega
    rw [hc]
    conv_rhs => rw [he]
    rw [ht]
    calc
      _ ≤ 32*((g/2-2)+2+1)^3+
          (24*(g/2-2)^3+132*(g/2-2)^2+186*(g/2-2)+11) := by omega
      _ = _ := by ring

theorem cubic_covers_work (g : ℕ) (hg : 4≤g) : 8*(g+3)≤g^3 := by
  have ht : g=(g-4)+4 := by omega
  rw [ht]
  calc
    _ ≤ 8*((g-4)+4+3)+((g-4)^3+12*(g-4)^2+40*(g-4)+8) := by omega
    _ = _ := by ring

theorem transform_capacity_identity (h : ℕ) :
    (2:ℕ)^(h/2+1)*2^((h+1)/2+1)=4*2^h := by
  rw [← pow_add,show h/2+1+((h+1)/2+1)=h+2 by omega,pow_add]
  norm_num
  ring

theorem normalized_recurrence_bound (F : ℕ→ℝ) (C A : ℝ)
    (hC : 0≤C) (hCA : C≤A)
    (hBase : ∀ h : ℕ,h≤5 → F h≤A*((max 1 (h-2):ℕ):ℝ)^3)
    (hStep : ∀ h : ℕ,6≤h →
      F h≤4*F ((h+1)/2+1)+C*((h+1:ℕ):ℝ)) :
    ∀ h : ℕ,F h≤A*((max 1 (h-2):ℕ):ℝ)^3 := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hb : h≤5
    · exact hBase h hb
    have hh : 6≤h := by omega
    let k : ℕ:=(h+1)/2+1
    have hk : k<h := by dsimp [k]; omega
    have hi:=ih k hk
    have hA : 0≤A := le_trans hC hCA
    have hcNat:=half_cubic_contraction (h-2) (by omega)
    have hwNat:=cubic_covers_work (h-2) (by omega)
    have hc : (32:ℝ)*(((h-2+1)/2:ℕ):ℝ)^3≤7*((h-2:ℕ):ℝ)^3 := by exact_mod_cast hcNat
    have hw : (8:ℝ)*(((h-2:ℕ):ℝ)+3)≤((h-2:ℕ):ℝ)^3 := by exact_mod_cast hwNat
    have hca:=mul_le_mul_of_nonneg_left hc hA
    have hwa:=mul_le_mul_of_nonneg_left hw hA
    have hm : max 1 (k-2)=(h-2+1)/2 := by dsimp [k]; omega
    have hp : h+1=(h-2)+3 := by omega
    calc
      F h ≤ 4*F k+C*((h+1:ℕ):ℝ) := hStep h hh
      _ ≤ 4*(A*((max 1 (k-2):ℕ):ℝ)^3)+A*((h+1:ℕ):ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
          (mul_le_mul_of_nonneg_right hCA (by positivity))
      _ ≤ A*((h-2:ℕ):ℝ)^3 := by
        rw [hm,hp,Nat.cast_add,Nat.cast_ofNat]
        nlinarith only [hca,hwa]
      _ = A*((max 1 (h-2):ℕ):ℝ)^3 := by rw [max_eq_right (by omega)]

theorem normalized_log_cube_bound (F : ℕ→ℝ) (C A : ℝ)
    (hC : 0≤C) (hCA : C≤A)
    (hBase : ∀ h : ℕ,h≤5 → F h≤A*((max 1 (h-2):ℕ):ℝ)^3)
    (hStep : ∀ h : ℕ,6≤h → F h≤4*F ((h+1)/2+1)+C*((h+1:ℕ):ℝ))
    (h : ℕ) : F h≤A*((h+1:ℕ):ℝ)^3 := by
  apply (normalized_recurrence_bound F C A hC hCA hBase hStep h).trans
  apply mul_le_mul_of_nonneg_left ?_ (le_trans hC hCA)
  gcongr
  exact_mod_cast (show max 1 (h-2)≤h+1 by omega)

end NLARootQuotientFFTComplexity
end
