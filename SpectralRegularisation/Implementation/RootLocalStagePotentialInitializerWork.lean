module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialProxyWork

@[expose] public section

/-! The actual initialized Bnew is compared with the retained seed at91086.
This is one omitted-proxy prefix change with error<=eta; the semantic proxy
is zero. This consumer does not assert a new physical proxy-word producer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp
open NLARootOldPoleSeedFacts NLARootOldPoleRuntimeMeaning
  NLARootOldPoleInitialGeometry NLARootOldPoleReferenceDistance
  NLARootOldPoleFrobenius NLARootOldPoleDirections NLARootOldPoleInitialBounds
  NLARootOldPoleDiscriminant
open scoped BigOperators Matrix.Norms.L2Operator

theorem initializer_proxy (p : Parameters) (q R : ℕ)
    (radiusInitial initial final : MachineState) (A Xold Yold : CMatrix p.n)
    (seed : NLARootOldPoleSeedFacts.SeedFacts p.n initial A Xold Yold)
    (hn : initial.indices 0=p.n) (hd : initial.registers 90000=p.delta)
    (hL : initial.indices 91010=p.L) (hr : initial.registers 106180=p.radius)
    (radius : NLARootPaperDyadicRadius.Result radiusInitial initial)
    (runtime : NLARootOldPoleInitialRuntime.Result q R initial final) :
    seedOfWords p.n final=seedOfWords p.n initial ∧
    proxyError (seedOfWords p.n final) (initializedPoint p.n final) ≤ eta p ∧
    potential p (initializedPoint p.n final) ≥
      Real.log ‖(seedOfWords p.n initial).charpoly.discr‖-1 := by
  let Bs := seedOfWords p.n initial
  let X : CMatrix p.n := mat p.n initial 91088
  let Y : CMatrix p.n := mat p.n initial 91089
  let sigma := updateScale p.n p.L p.delta p.radius
  let u := rightDirection X (fieldScale X)
  let v := leftDirection Y (fieldScale Y)
  have hp : final.indices 91086=initial.indices 91086 :=
    runtime.high_indices 91086 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hSeedFrame : seedOfWords p.n final=seedOfWords p.n initial := by
    unfold seedOfWords
    rw [hp]
    exact NLASeedEigenvectorDirectMeaning.matrix_prefix p.n (initial.indices 91086)
      (initial.indices 31) initial.memory final.memory seed.b_span
      (fun a ha=>runtime.memory a (Or.inl ha))
  have hCurrent : (initializedPoint p.n final).B=Bs+(sigma:ℂ) • outerProduct u v := by
    have hm := matrix_value runtime
    rw [hn,hL,hd,hr] at hm
    exact hm
  have hu := right_norm_le_one (by have:=p.order;omega : 1≤p.n) X
  have hv := left_norm_le_one (by have:=p.order;omega : 1≤p.n) Y
  change ‖(toLp 2 u : EuclideanSpace ℂ (Fin p.n))‖≤1 at hu
  change ‖(toLp 2 v : EuclideanSpace ℂ (Fin p.n))‖≤1 at hv
  have hMin : 0<min p.radius (eta p) := lt_min p.radius_positive (eta_positive p)
  have hG := G0_positive p
  have hsigma : 0<sigma :=
    starter_scale_positive p.n (by have:=p.order;omega) (min p.radius (eta p)) (G0 p) hMin hG
  have hsigmaEta : sigma≤eta p :=
    (starter_scale_le_h p.n (by have:=p.order;omega) (min p.radius (eta p)) (G0 p)
      (le_of_lt hMin)).trans (min_le_right _ _)
  have hOuter : frob (outerProduct u v)≤1 := by
    rw [frob_outer]
    simpa using mul_le_mul hu hv (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hPerturbation : frob ((sigma:ℂ) • outerProduct u v)≤eta p := by
    rw [frob_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsigma]
    calc
      sigma*frob (outerProduct u v) ≤ sigma*1 :=
        mul_le_mul_of_nonneg_left hOuter (le_of_lt hsigma)
      _ ≤ eta p := by simpa using hsigmaEta
  have hProxy : proxyError (seedOfWords p.n final) (initializedPoint p.n final)≤eta p := by
    rw [hSeedFrame]
    change frob ((initializedPoint p.n final).B-Bs-0)≤eta p
    rw [hCurrent]
    simpa using hPerturbation
  have hSeedNorm : ‖Bs‖≤2 := by
    have he := seed.error
    rw [hd] at he
    change ‖Bs-A‖<p.delta/4 at he
    have hb : ‖Bs‖≤‖Bs-A‖+‖A‖ := by simpa using norm_add_le (Bs-A) A
    nlinarith [seed.input_norm,p.delta_half]
  have hGap := seed.node_gap
  rw [hd] at hGap
  have hSeedLower := NLARootOldPoleSeedDiscriminant.paper_G0_lower
    (by have:=p.order;omega : 1≤p.n) (mat p.n initial 91086) X Y (nodes p.n initial)
    seed.inverse.2 seed.diagonalization p.delta p.delta_positive hGap
  change 16*G0 p≤‖Bs.charpoly.discr‖ at hSeedLower
  have hSeedPositive : 0<‖Bs.charpoly.discr‖ :=
    (mul_pos (by norm_num : (0:ℝ)<16) hG).trans_le hSeedLower
  have hLower : G0 p≤‖Bs.charpoly.discr‖ := by linarith
  have hEta := eta_le_delta_div p.n p.L p.delta (by have:=p.order;omega)
    p.level_positive (le_of_lt p.delta_positive)
  change eta p≤p.delta/(2:ℝ)^30 at hEta
  have hMinOne : min p.radius (eta p)<1 := by
    have hmin := min_le_right p.radius (eta p)
    nlinarith [p.delta_half]
  have hRet := starter_discriminant_retention p.order Bs u v hSeedNorm hu hv
    (min p.radius (eta p)) (G0 p) hMin hMinOne hG hLower
  change (1-1/(500*(p.n:ℝ)^3))*‖Bs.charpoly.discr‖≤
    ‖(Bs+(sigma:ℂ) • outerProduct u v).charpoly.discr‖ at hRet
  have hnR : (2:ℝ)≤p.n := by exact_mod_cast p.order
  have hn3 : (8:ℝ)≤(p.n:ℝ)^3 := by nlinarith [sq_nonneg ((p.n:ℝ)-2)]
  have hden : 0<500*(p.n:ℝ)^3 := by positivity
  have hinv : 1/(500*(p.n:ℝ)^3)≤1/2 := (div_le_iff₀ hden).2 (by nlinarith)
  have hhalf : (1/2:ℝ)*‖Bs.charpoly.discr‖≤
      ‖(Bs+(sigma:ℂ) • outerProduct u v).charpoly.discr‖ := by nlinarith
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<1/2) hSeedPositive) hhalf
  rw [Real.log_mul (by norm_num : (1/2:ℝ)≠0) (ne_of_gt hSeedPositive)] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hhalfLog : Real.log (1/2:ℝ)≥ -1 := by
    rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv]
    linarith
  have hPotential : potential p (initializedPoint p.n final)≥Real.log ‖Bs.charpoly.discr‖-1 := by
    change Real.log ‖(initializedPoint p.n final).B.charpoly.discr‖-
      nu p*frobeniusSquared (0:CMatrix p.n)≥Real.log ‖Bs.charpoly.discr‖-1
    rw [hCurrent]
    simp only [frobeniusSquared,Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),
      Finset.sum_const_zero,mul_zero,sub_zero]
    linarith
  exact ⟨hSeedFrame,hProxy,hPotential⟩

end NLARootLocalStagePotential
end
