module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace NLARootAssemblyRecurrence

/-- The quantitative last step in eq. `assembly-sum-recurrence`.
The output includes the similarity back to the original coordinates. -/
theorem projector_stage {n ell L δ Q S F d ch out : ℝ}
    (hn : 1 ≤ n) (hL : 1 ≤ L) (_he : 0 ≤ ell) (hen : ell ≤ n)
    (hδ : 0 < δ) (hδhalf : δ < 1/2) (hQ : 1 ≤ Q)
    (hch : 1 ≤ ch) (hd : 0 ≤ d) (hdb : d ≤ 33 * δ / 1024)
    (hS : S ≤ 8 * (1.02 * Q) * Real.sqrt n)
    (hF : F ≤ 1048576 * Real.sqrt ell / δ + 21 * Real.sqrt (n * L))
    (hout : out ≤ 1.02 * (S + (1 + S + 2 * d * (1.02 * Q) * F) * ch)) :
    out ≤ 262144 * Q * Real.sqrt (n * L) * ch := by
  let Z := Real.sqrt (n * L)
  have hnn : 0 ≤ n := by linarith
  have hnL : n ≤ n * L := by nlinarith [mul_nonneg hnn (sub_nonneg.mpr hL)]
  have hnZ : Real.sqrt n ≤ Z := Real.sqrt_le_sqrt hnL
  have heZ : Real.sqrt ell ≤ Z := Real.sqrt_le_sqrt (hen.trans hnL)
  have hZ : 1 ≤ Z := (by simpa using (Real.sqrt_le_sqrt hn) : 1 ≤ Real.sqrt n).trans hnZ
  have hQ0 : 0 ≤ Q := by linarith
  have hch0 : 0 ≤ ch := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hQZ : 1 ≤ Q * Z := by simpa using mul_le_mul hQ hZ (by norm_num) hQ0
  have hSF : S ≤ 16 * (Q * Z) := by
    nlinarith only [hS, mul_le_mul_of_nonneg_left hnZ hQ0, mul_nonneg hQ0 (Real.sqrt_nonneg n)]
  have hdF : d * F ≤ 33793 * Z := by
    calc _ ≤ (33 * δ / 1024) * (1048576 * Real.sqrt ell / δ + 21 * Z) :=
           (mul_le_mul_of_nonneg_left hF hd).trans
             (mul_le_mul_of_nonneg_right hdb (by positivity))
         _ = 33792 * Real.sqrt ell + (693/1024) * δ * Z := by field_simp; ring
         _ ≤ _ := by nlinarith only [heZ, hZ0, mul_le_mul_of_nonneg_right (le_of_lt hδhalf) hZ0]
  have hdFQ := mul_le_mul_of_nonneg_left hdF hQ0
  have hfactor : 1 + S + 2 * d * (1.02 * Q) * F ≤ 70000 * (Q * Z) := by
    nlinarith only [hSF, hQZ, hdFQ]
  have hSch : S ≤ 16 * (Q * Z) * ch := hSF.trans
    (le_mul_of_one_le_right (by positivity) hch)
  apply hout.trans
  have hfch := mul_le_mul_of_nonneg_right hfactor hch0
  nlinarith only [hfch,hSch,mul_nonneg (mul_nonneg hQ0 hZ0) hch0]


/-- Composition along the two accelerated levels and the terminal level.
The hypotheses are the three local projector bounds after inserting the
cutoffs, together with the dimension, logarithm and tolerance bounds.
A scalar or empty child can be padded by a factor of one. -/
theorem three_level_sum {N n₁ n₂ δ L A B T S₀ S₁ S₂ : ℝ}
    (hN : 1 ≤ N) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hn₁ : n₁ ≤ N ^ (947/1000 : ℝ)) (hn₂ : n₂ ≤ n₁ ^ (39/50 : ℝ))
    (h₀ : S₀ ≤ A * (1/δ) * L * N ^ (4053/2000 : ℝ) * S₁)
    (hm : S₁ ≤ B * (64/δ) * (3*L) * n₁ ^ (211/100 : ℝ) * S₂)
    (ht : S₂ ≤ T * (4096/δ) * Real.sqrt (3*L) * n₂ ^ (3/2 : ℝ)) :
    S₀ ≤ (1572864 * A * B * T) * (1/δ)^3 * L ^ (5/2 : ℝ) * N ^ (256633/50000 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hn₁' : n₁ ^ (211/100 : ℝ) ≤ N ^ (199817/100000 : ℝ) := by
    calc _ ≤ (N ^ (947/1000 : ℝ)) ^ (211/100 : ℝ) :=
           Real.rpow_le_rpow h₁ hn₁ (by norm_num)
         _ = _ := by rw [← Real.rpow_mul hN0.le]; norm_num
  have hn₂' : n₂ ^ (3/2 : ℝ) ≤ N ^ (110799/100000 : ℝ) := by
    have hb : n₁ ^ (39/50 : ℝ) ≤ (N ^ (947/1000 : ℝ)) ^ (39/50 : ℝ) :=
      Real.rpow_le_rpow h₁ hn₁ (by norm_num)
    calc _ ≤ ((N ^ (947/1000 : ℝ)) ^ (39/50 : ℝ)) ^ (3/2 : ℝ) :=
           Real.rpow_le_rpow h₂ (hn₂.trans hb) (by norm_num)
         _ = _ := by rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]; norm_num
  have hsqr : Real.sqrt (3*L) ≤ 2 * Real.sqrt L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hL0.le]
    linarith
  have ht' : S₂ ≤ T * (4096/δ) * (2 * Real.sqrt L) * N ^ (110799/100000 : ℝ) := by
    apply ht.trans
    gcongr
  have hm' : S₁ ≤ (B * (64/δ) * (3*L) * N ^ (199817/100000 : ℝ)) *
      (T * (4096/δ) * (2*Real.sqrt L) * N ^ (110799/100000 : ℝ)) := by
    apply hm.trans
    calc _ ≤ (B * (64/δ) * (3*L) * n₁ ^ (211/100 : ℝ)) *
          (T * (4096/δ) * (2*Real.sqrt L) * N ^ (110799/100000 : ℝ)) :=
            mul_le_mul_of_nonneg_left ht' (by positivity)
         _ ≤ _ := by gcongr
  have hnPower : N ^ (4053/2000 : ℝ) * N ^ (199817/100000 : ℝ) *
      N ^ (110799/100000 : ℝ) = N ^ (256633/50000 : ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have hlogPow : L ^ (5/2 : ℝ) = L * L * Real.sqrt L := by
    rw [show (5/2:ℝ) = (1+1)+(1/2:ℝ) by norm_num,Real.rpow_add hL0,Real.rpow_add hL0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left hm' (by positivity :
    0 ≤ A * (1/δ) * L * N ^ (4053/2000 : ℝ))).trans
  rw [← hnPower,hlogPow]
  apply le_of_eq
  ring


/-- Uniform inverse-gap bound through both accelerated calls and the terminal
child. Each merging operation uses the maximum of retained, halved child,
and cross-pair inverse bounds. -/
theorem three_level_gap {N n₁ n₂ δ L A Q₀ Q₁ B₀ B₁ M₀ M₁ M₂ : ℝ}
    (hN : 1 ≤ N) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hδ : 0 < δ)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hn₁ : n₁ ≤ N ^ (947/1000 : ℝ))
    (hn₂ : n₂ ≤ n₁ ^ (39/50 : ℝ))
    (hq₀ : Q₀ ≤ A * (1/δ) * Real.sqrt L * N ^ (3053/2000 : ℝ))
    (hq₁ : Q₁ ≤ A * (64/δ) * Real.sqrt (3*L) * n₁ ^ (161/100 : ℝ))
    (hb₀ : B₀ ≤ A * (1/δ) * N) (hb₁ : B₁ ≤ A * (64/δ) * n₁)
    (ht : M₂ ≤ A * (4096/δ) * Real.sqrt (3*L) * n₂)
    (hm : M₁ ≤ max Q₁ (max (M₂/2) B₁)) (hr : M₀ ≤ max Q₀ (max (M₁/2) B₀)) :
    M₀ ≤ (8192*A) * (1/δ) * Real.sqrt L * N ^ (3053/2000 : ℝ) := by
  let V := N ^ (3053/2000 : ℝ)
  let b := A * (1/δ) * Real.sqrt L * V
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hh : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsqrt : Real.sqrt (3*L) ≤ 2 * Real.sqrt L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow,Real.sq_sqrt hL0.le]
    linarith
  have hvN : N ≤ V := by
    calc N = N ^ (1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hv₁ : n₁ ≤ V := hn₁.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hv₂ : n₂ ≤ V := by
    apply hn₂.trans ((Real.rpow_le_rpow h₁ hn₁ (by norm_num : (0:ℝ) ≤ 39/50)).trans _)
    rw [← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hvp : n₁ ^ (161/100 : ℝ) ≤ V := by
    apply (Real.rpow_le_rpow h₁ hn₁ (by norm_num : (0:ℝ) ≤ 161/100)).trans
    rw [← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hq₁' : Q₁ ≤ 128*b := by
    apply hq₁.trans
    calc _ ≤ A * (64/δ) * (2*Real.sqrt L) * V := by gcongr
         _ = _ := by dsimp [b]; ring
  have ht' : M₂ ≤ 8192*b := by
    apply ht.trans
    calc _ ≤ A * (4096/δ) * (2*Real.sqrt L) * V := by gcongr
         _ = _ := by dsimp [b]; ring
  have hsN : N ≤ Real.sqrt L * V := hvN.trans (le_mul_of_one_le_left hV hh)
  have hsn : n₁ ≤ Real.sqrt L * V := hv₁.trans (le_mul_of_one_le_left hV hh)
  have hb₁' : B₁ ≤ 64*b := by
    apply hb₁.trans ((mul_le_mul_of_nonneg_left hsn (by positivity : 0 ≤ A * (64/δ))).trans_eq _)
    dsimp [b]; ring
  have hb₀' : B₀ ≤ b := by
    apply hb₀.trans ((mul_le_mul_of_nonneg_left hsN (by positivity : 0 ≤ A * (1/δ))).trans_eq _)
    dsimp [b]; ring
  have hm' : M₁ ≤ 8192*b := hm.trans (max_le (by linarith only [hq₁',hb]) (max_le
    (by linarith only [ht',hb]) (by linarith only [hb₁',hb])))
  have hq₀' : Q₀ ≤ b := hq₀
  have hr' : M₀ ≤ 8192*b := hr.trans (max_le (by linarith only [hq₀',hb]) (max_le
    (by linarith only [hm',hb]) (by linarith only [hb₀',hb])))
  apply hr'.trans_eq
  dsimp [b,V]; ring


/-- Insert the accelerated cutoff and the floor-mass lower bound into the
two factors required by the global sum and gap inductions. -/
theorem accelerated_cutoff {n L m δ Q α : ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (hm : 0 < m) (hδ : 0 < δ)
    (hfloor : n ^ α / 2 ≤ m)
    (hcut : Q ≤ 2^70 * n^2 * Real.sqrt L / (δ * Real.sqrt m)) :
    Q ≤ 2^71 * (1/δ) * Real.sqrt L * n ^ (2 - α/2) ∧
    262144 * Q * Real.sqrt (n * L) ≤
      2^89 * (1/δ) * L * n ^ ((5-α)/2) := by
  have hnα : 0 < n^(α/2) := Real.rpow_pos_of_pos hn _
  have hp : (n^(α/2))^2 = n^α := by
    rw [← Real.rpow_mul_natCast hn.le]; congr 1; push_cast; ring
  have hroot : n^(α/2) / 2 ≤ Real.sqrt m := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hm.le,div_pow,hp]
    nlinarith [hfloor,Real.rpow_nonneg hn.le α]
  have h2 : n ^ (2 - α/2) * n ^ (α/2) = n ^ (2:ℕ) := by
    rw [← Real.rpow_add hn,sub_add_cancel]; norm_num
  have hQ : Q ≤ 2^71 * (1/δ) * Real.sqrt L * n ^ (2 - α/2) := by
    apply hcut.trans
    calc _ ≤ 2^70 * n^2 * Real.sqrt L / (δ * (n^(α/2)/2)) :=
           div_le_div_of_nonneg_left (by positivity) (by positivity)
             (mul_le_mul_of_nonneg_left hroot hδ.le)
         _ = _ := by rw [← h2]; field_simp
  refine ⟨hQ, ?_⟩
  have hp' : n^(2-α/2) * Real.sqrt n = n^((5-α)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn]; congr 1; ring
  calc _ ≤ 262144 * (2^71 * (1/δ) * Real.sqrt L * n^(2-α/2)) * Real.sqrt (n*L) := by gcongr
       _ = _ := by
         rw [Real.sqrt_mul hn.le,← hp',← Real.sq_sqrt hL]
         simp only [Real.sqrt_sq (Real.sqrt_nonneg L)]
         ring

theorem terminal_cutoff {n L δ Q : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hcut : Q ≤ 2^70 * n * Real.sqrt L / δ) :
    8 * Q * Real.sqrt n ≤ 2^73 * (1/δ) * Real.sqrt L * n ^ (3/2 : ℝ) := by
  have hp : n * Real.sqrt n = n^(3/2 : ℝ) := by
    calc n * Real.sqrt n = n^(1 : ℝ) * n^(1/2 : ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
         _ = _ := by rw [← Real.rpow_add hn]; norm_num
  calc _ ≤ 8 * (2^70 * n * Real.sqrt L / δ) * Real.sqrt n := by gcongr
       _ = _ := by rw [← hp]; ring

end NLARootAssemblyRecurrence

end
