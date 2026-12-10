module

public import SpectralRegularisation.Implementation.RootOldPoleDyadicScaleWork
public import SpectralRegularisation.Implementation.RootOldPoleSeparationWork
public import SpectralRegularisation.Implementation.RootOldPoleRootGapWork

@[expose] public section

/-! Exact positive dyadic arithmetic and exponent margins for the original
paper H. These are proof-side inequalities, not native numeric execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleEnvelopeAlgebra
open DeterministicSpectralRegularisation NLARootOldPoleDyadicScale

theorem mul_lower_dyadic (x y : ℝ) (a b : ℕ)
    (hx : ((2:ℝ)^a)⁻¹ ≤ x) (hy : ((2:ℝ)^b)⁻¹ ≤ y) :
    ((2:ℝ)^(a+b))⁻¹ ≤ x*y := by
  have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ ((2:ℝ)^a)⁻¹).trans hx
  calc
    _=((2:ℝ)^a)⁻¹*((2:ℝ)^b)⁻¹ := by simp only [pow_add,mul_inv_rev];ring
    _ ≤ _ := mul_le_mul hx hy (by positivity) hx0

theorem pow_lower_dyadic (x : ℝ) (a k : ℕ) (hx : ((2:ℝ)^a)⁻¹ ≤ x) :
    ((2:ℝ)^(a*k))⁻¹ ≤ x^k := by
  rw [pow_mul,←inv_pow]
  exact pow_le_pow_left₀ (by positivity) hx k

theorem reciprocal_distance_upper (distance : ℝ) (a b : ℕ)
    (hLower : ((2:ℝ)^a)⁻¹ ≤ distance) (hab : a ≤ b) : distance⁻¹ ≤ (2:ℝ)^b := by
  have h:=inv_anti₀ (by positivity : (0:ℝ)<((2:ℝ)^a)⁻¹) hLower
  simp only [inv_inv] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) hab)

theorem seed_gap_lower_cover {n L : ℕ} (delta : ℝ) (hn : 1 ≤ n) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    ((2:ℝ)^L)⁻¹ ≤ delta/(8*(n:ℝ)) := by
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h:= (div_le_iff₀ hd).mp hCover
  apply (le_div_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ))).mpr
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^L)).mpr
  nlinarith only [h,hN]

theorem pole_exponent_margin (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    ((42+5*L)+(L*(n*(n-1))+4)+10+13*L+3*(n*(n-1)))+
        2*(3*L+2*(64*n*n*L+L+1)+1)+L*(n-1)+2*(n-1) ≤ 1024*n*n*L := by
  have hNN : n ≤ n*n := by nlinarith only [hn]
  have hN1 : n-1 ≤ n*n := (Nat.sub_le n 1).trans hNN
  have hD : n*(n-1) ≤ n*n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hBig : n*n ≤ n*n*L := by simpa only [mul_one] using Nat.mul_le_mul_left (n*n) hL
  have hDL:=Nat.mul_le_mul_right L hD
  have hAL:=Nat.mul_le_mul_right L hN1
  have hDB:=hD.trans hBig
  have hAB:=hN1.trans hBig
  have hNN1 : 1 ≤ n*n := by nlinarith only [hn]
  have hLB : L ≤ n*n*L := by simpa only [one_mul] using Nat.mul_le_mul_right L hNN1
  have hOne : 1 ≤ n*n*L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  nlinarith only [hDL,hAL,hDB,hAB,hLB,hOne]

theorem gap_exponent_margin (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    L*(n*(n-1))+4+2*(n*(n-1)) ≤ 1024*n*n*L := by
  have hD : n*(n-1) ≤ n*n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hBig : n*n ≤ n*n*L := by simpa only [mul_one] using Nat.mul_le_mul_left (n*n) hL
  have hDL:=Nat.mul_le_mul_right L hD
  have hDB:=hD.trans hBig
  have hOne : 1 ≤ n*n*L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  nlinarith only [hDL,hDB,hOne]

theorem paper_exponent_margin (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    1024*n*n*L ≤ (256*n*L)^8 := by
  have hL2 : L ≤ L^2 := by nlinarith only [hL]
  have hCross:=Nat.mul_le_mul_left (n*n) hL2
  have hBase : 1 ≤ 256*n*L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  calc
    _ ≤ (256*n*L)^2 := by nlinarith only [hCross]
    _ ≤ _ := pow_le_pow_right₀ hBase (by decide : 2 ≤ 8)

end NLARootOldPoleEnvelopeAlgebra
end
