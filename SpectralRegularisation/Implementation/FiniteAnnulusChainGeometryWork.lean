module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

/-! Geometry of a produced finite prefix only. There is no hypothesis about
an unexecuted radius or movement after the last disk. The source depth counts
J disks r0,...,r(J-1), whose centres are c1,...,cJ. -/
noncomputable section
set_option autoImplicit false
namespace NLAFiniteAnnulusChainGeometry

theorem radius_decay_prefix (J : ℕ) (r : ℕ→ℝ)
    (hNonneg : ∀ j, j<J → 0≤r j)
    (hContract : ∀ j, j+1<J → r (j+1)≤r j/50) :
    ∀ j, j<J → r j≤r 0*(1/2:ℝ)^j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hp:=ih (by omega)
    have hc:=hContract j hj
    have hn:=hNonneg j (by omega)
    rw [pow_succ]
    nlinarith

theorem tail_potential_prefix (J : ℕ) (c : ℕ→ℂ) (r : ℕ→ℝ)
    (hMove : ∀ j, j<J → ‖c (j+1)-c j‖≤2*r j)
    (hContract : ∀ j, j+1<J → r (j+1)≤r j/50) :
    ∀ j, 1≤j → j<J →
      ‖c (j+1)-c 1‖+(2/49:ℝ)*r j≤(100/49:ℝ)*r 1 := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjJ
    by_cases hz : j=0
    · subst j
      have hm:=hMove 1 hjJ
      norm_num only [zero_add] at *
      linarith
    · have hp:=ih (by omega) (by omega)
      have hm:=hMove (j+1) hjJ
      have hc:=hContract j hjJ
      have ht : ‖c (j+1+1)-c 1‖≤‖c (j+1+1)-c (j+1)‖+‖c (j+1)-c 1‖ := by
        have h:=norm_add_le (c (j+1+1)-c (j+1)) (c (j+1)-c 1)
        rw [sub_add_sub_cancel] at h
        exact h
      nlinarith

theorem terminal_displacement_prefix (J : ℕ) (hJ : 2≤J)
    (c : ℕ→ℂ) (r : ℕ→ℝ) (hPos : 0<r 0)
    (hNonneg : ∀ j, j<J → 0≤r j)
    (hFirst : r 0/2≤‖c 1-c 0‖)
    (hMove : ∀ j, j<J → ‖c (j+1)-c j‖≤2*r j)
    (hContract : ∀ j, j+1<J → r (j+1)≤r j/50) :
    r 0/3<‖c J-c 0‖ := by
  have hp:=tail_potential_prefix J c r hMove hContract (J-1) (by omega) (by omega)
  have hLast : J-1+1=J := by omega
  rw [hLast] at hp
  have hn:=hNonneg (J-1) (by omega)
  have hc:=hContract 0 (by omega)
  have ht : ‖c 1-c 0‖≤‖c J-c 1‖+‖c J-c 0‖ := by
    have h:=norm_add_le (c 1-c J) (c J-c 0)
    rw [sub_add_sub_cancel,norm_sub_rev (c 1) (c J)] at h
    exact h
  nlinarith

theorem source_final_index_power (s : ℕ) :
    200*s≤(2:ℕ)^(2+Nat.clog 2 (100*s)-1) := by
  have h:=Nat.le_pow_clog (by decide : 1<(2:ℕ)) (100*s)
  have he : 2+Nat.clog 2 (100*s)-1=Nat.clog 2 (100*s)+1 := by omega
  rw [he,pow_succ]
  omega

theorem source_terminal_disk_radius (s : ℕ) (hs : 0<s) (r : ℕ→ℝ)
    (hNonneg : ∀ j, j<2+Nat.clog 2 (100*s) → 0≤r j)
    (hContract : ∀ j, j+1<2+Nat.clog 2 (100*s) → r (j+1)≤r j/50) :
    (s:ℝ)*(r (2+Nat.clog 2 (100*s)-1)/100)≤r 0/100 := by
  let J:=2+Nat.clog 2 (100*s)
  have hJ : 2≤J := by dsimp [J];omega
  have hDecay:=radius_decay_prefix J r hNonneg hContract (J-1) (by omega)
  have hn:=hNonneg (J-1) (by omega)
  have hn0:=hNonneg 0 (by omega)
  have hPow : 200*(s:ℝ)≤(2:ℝ)^(J-1) := by
    exact_mod_cast source_final_index_power s
  have hp : 0<(2:ℝ)^(J-1) := by positivity
  rw [one_div_pow] at hDecay
  have hProduct : r (J-1)*(2:ℝ)^(J-1)≤r 0 := by
    apply (le_div_iff₀ hp).mp
    simpa only [div_eq_mul_inv,one_div,one_mul] using hDecay
  have hScale : (200*(s:ℝ))*r (J-1)≤r 0 :=
    (mul_le_mul_of_nonneg_right hPow hn).trans (by simpa only [mul_comm] using hProduct)
  change (s:ℝ)*(r (J-1)/100)≤r 0/100
  nlinarith

theorem source_prefix_terminal_geometry (s : ℕ) (hs : 0<s)
    (c : ℕ→ℂ) (r : ℕ→ℝ) (hPos : 0<r 0)
    (hNonneg : ∀ j, j<2+Nat.clog 2 (100*s) → 0≤r j)
    (hFirst : r 0/2≤‖c 1-c 0‖)
    (hMove : ∀ j, j<2+Nat.clog 2 (100*s) → ‖c (j+1)-c j‖≤2*r j)
    (hContract : ∀ j, j+1<2+Nat.clog 2 (100*s) → r (j+1)≤r j/50) :
    r 0/3<‖c (2+Nat.clog 2 (100*s))-c 0‖ ∧
      (s:ℝ)*(r (2+Nat.clog 2 (100*s)-1)/100)≤r 0/100 := by
  exact ⟨terminal_displacement_prefix _ (by omega) c r hPos hNonneg hFirst hMove hContract,
    source_terminal_disk_radius s hs r hNonneg hContract⟩

end NLAFiniteAnnulusChainGeometry
end
