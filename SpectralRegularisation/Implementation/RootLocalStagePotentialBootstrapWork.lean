module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialProxyWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogBudgetWork

@[expose] public section

/-! Conditional mathematical consumers only. The floor and finite ledger
must later be derived from actual accepted updates and physical scheduling;
none is an extra input to an executed local loop or Main. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem dimension_level_mass (p : Parameters) : 1≤(p.n:ℝ)^2*(p.L:ℝ) := by
  have hn : (1:ℝ)≤p.n := by exact_mod_cast (by have:=p.order;omega : 1≤p.n)
  have hL : (1:ℝ)≤p.L := by exact_mod_cast p.level_positive
  have hn2 : (1:ℝ)≤(p.n:ℝ)^2 := by nlinarith
  simpa using mul_le_mul hn2 hL (by norm_num : (0:ℝ)≤1) (sq_nonneg (p.n:ℝ))

theorem log_sixteen_gt_two : (2:ℝ)<Real.log 16 := by
  have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
  have h23 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  have hp : Real.log (1/2:ℝ)=Real.log (3/4:ℝ)+Real.log (2/3:ℝ) := by
    rw [show (1/2:ℝ)=(3/4:ℝ)*(2/3:ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hi : Real.log (1/2:ℝ)= -Real.log (2:ℝ) := by
    rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv]
  have h16 : Real.log (16:ℝ)=4*Real.log (2:ℝ) := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  linarith

theorem bootstrap_from_derived_floor (p : Parameters) (A Bseed : CMatrix p.n)
    (x : Point p.n) (hInput : ‖A‖ ≤ 1) (hSeedError : ‖Bseed-A‖ < p.delta/4)
    (hSeed : (p.delta/(8*(p.n:ℝ)))^(d p) ≤ ‖Bseed.charpoly.discr‖)
    (hCurrentNonzero : x.B.charpoly.discr≠0) (hNorm : ‖x.B‖ ≤ 2)
    (hProxy : proxyError Bseed x ≤ (T p:ℝ)*eta p)
    (hFloor : Real.log ‖Bseed.charpoly.discr‖-2 ≤ potential p x) :
    frob x.E < p.delta/(2:ℝ)^10 ∧ ‖x.B-A‖ < p.delta/3 ∧
      ‖x.B‖ < 2 ∧ G0 p < ‖x.B.charpoly.discr‖ ∧ x.B.charpoly.Separable := by
  have hd := p.delta_positive
  have hmass := dimension_level_mass p
  let a : ℝ := (p.n:ℝ)^2*(p.L:ℝ)
  have ha : 0<a := by dsimp [a];linarith
  have hUpper := potential_upper p Bseed (⟨x.B,0⟩:Point p.n) hSeed hCurrentNonzero hNorm
  simp only [potential,frobeniusSquared,Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,mul_zero,sub_zero] at hUpper
  have hpenUpper : nu p*frobeniusSquared x.E<4*a := by
    dsimp [a]
    unfold potential at hFloor
    nlinarith
  have heq : nu p*frobeniusSquared x.E=
      ((2:ℝ)^24*a*frobeniusSquared x.E)/p.delta^2 := by unfold nu;dsimp [a];ring
  rw [heq] at hpenUpper
  have hclear := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hpenUpper
  have hfactor : a*((2:ℝ)^24*frobeniusSquared x.E)<a*(4*p.delta^2) := by nlinarith
  have hscaled : (2:ℝ)^24*frobeniusSquared x.E<4*p.delta^2 := by
    by_contra h
    have hrev := mul_le_mul_of_nonneg_left (le_of_not_gt h) (le_of_lt ha)
    exact (not_lt_of_ge hrev) hfactor
  have hFS : frobeniusSquared x.E<(p.delta/(2:ℝ)^10)^2 := by
    norm_num at hscaled ⊢
    nlinarith [sq_pos_of_pos hd]
  have hE : frob x.E<p.delta/(2:ℝ)^10 := by
    apply (sq_lt_sq₀ (frob_nonneg x.E) (by positivity : (0:ℝ)≤p.delta/(2:ℝ)^10)).mp
    rw [frob,Real.sq_sqrt (frobeniusSquared_nonneg x.E)]
    exact hFS
  rw [T_eta p] at hProxy
  have hdecomp : x.B-A=(Bseed-A)+(x.B-Bseed-x.E)+x.E := by abel
  have hdist : ‖x.B-A‖≤‖Bseed-A‖+proxyError Bseed x+frob x.E := by
    rw [hdecomp]
    calc
      _ ≤ ‖(Bseed-A)+(x.B-Bseed-x.E)‖+‖x.E‖ := norm_add_le _ _
      _ ≤ ‖Bseed-A‖+‖x.B-Bseed-x.E‖+‖x.E‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖Bseed-A‖+proxyError Bseed x+frob x.E :=
        add_le_add (add_le_add le_rfl (operator_le_frob _)) (operator_le_frob _)
  have hFinal : ‖x.B-A‖<p.delta/3 := by nlinarith
  have hB : ‖x.B‖≤‖x.B-A‖+‖A‖ := by simpa using norm_add_le (x.B-A) A
  have hStrictNorm : ‖x.B‖<2 := by nlinarith [p.delta_half]
  have hG := G0_positive p
  have hSeedG : 16*G0 p≤‖Bseed.charpoly.discr‖ := by
    convert hSeed using 1 <;> unfold G0 <;> ring
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<16) hG) hSeedG
  rw [Real.log_mul (by norm_num : (16:ℝ)≠0) (ne_of_gt hG)] at hlog
  have hpen := mul_nonneg (le_of_lt (nu_positive p)) (frobeniusSquared_nonneg x.E)
  have hDlog : Real.log (G0 p)<Real.log ‖x.B.charpoly.discr‖ := by
    unfold potential at hFloor
    linarith [log_sixteen_gt_two]
  have hD : G0 p<‖x.B.charpoly.discr‖ := by
    by_contra h
    have hx := norm_pos_iff.mpr hCurrentNonzero
    have hc := Real.log_le_log hx (le_of_not_gt h)
    linarith
  have hSep := NLARootOldPoleInitialBounds.separable_of_discr_lower
    (by have:=p.order;omega) x.B (G0 p) hG (le_of_lt hD)
  exact ⟨hE,hFinal,hStrictNorm,hD,hSep⟩

theorem trial_norm (p : Parameters) (A B U C : CMatrix p.n)
    (hInput : ‖A‖ ≤ 1) (hBefore : ‖B-A‖ < p.delta/3)
    (hUpdate : ‖U‖ < 2*p.radius) (hCorrection : frob C ≤ eta p) :
    ‖B+U+C‖ < 2 := by
  have hB : ‖B‖≤‖B-A‖+‖A‖ := by simpa using norm_add_le (B-A) A
  have hC := (operator_le_frob C).trans hCorrection
  have he := NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta
    (by have:=p.order;omega) p.level_positive (le_of_lt p.delta_positive)
  change eta p≤p.delta/(2:ℝ)^30 at he
  have hbound : ‖B+U+C‖≤‖B‖+‖U‖+‖C‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le B U) le_rfl)
  have hr := radius_small p
  nlinarith [p.delta_positive,p.delta_half]

theorem count_from_derived_ledger (p : Parameters) (q changes : ℕ)
    (Bseed : CMatrix p.n) (x : Point p.n)
    (hSeed : (p.delta/(8*(p.n:ℝ)))^(d p) ≤ ‖Bseed.charpoly.discr‖)
    (hCurrentNonzero : x.B.charpoly.discr≠0) (hNorm : ‖x.B‖ ≤ 2)
    (hLedger : (q:ℝ)-2 ≤ potential p x-Real.log ‖Bseed.charpoly.discr‖)
    (hSchedule : changes ≤ 4*q+4) :
    (q:ℝ) < 2*(p.n:ℝ)^2*(p.L:ℝ)+2 ∧ changes < T p := by
  have hupper := potential_upper p Bseed x hSeed hCurrentNonzero hNorm
  have hq : (q:ℝ)<2*(p.n:ℝ)^2*(p.L:ℝ)+2 := by linarith
  have hchanges : (changes:ℝ)≤4*(q:ℝ)+4 := by exact_mod_cast hSchedule
  have hT : (T p:ℝ)=(65536:ℝ)*(p.n:ℝ)^2*(p.L:ℝ) := by norm_num [T]
  have hReal : (changes:ℝ)<(T p:ℝ) := by rw [hT];nlinarith [dimension_level_mass p]
  exact ⟨hq,by exact_mod_cast hReal⟩

end NLARootLocalStagePotential
end
