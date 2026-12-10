module


public import SpectralRegularisation.Implementation.RootAssemblyAdaptiveGridWork
public import SpectralRegularisation.Implementation.RootAssemblyBlockWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisProjectorsWork
public import SpectralRegularisation.Implementation.RootAssemblyWeightedResolventWork
public import SpectralRegularisation.Implementation.RootAssemblyPerturbationWork
public import SpectralRegularisation.Implementation.RootAssemblyRecurrenceWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyStage

open Matrix NLARootAssemblyBasisProjectors DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator BigOperators

theorem doubled_shifted_basis {ell : ℕ} (μ : Fin ell → ℂ)
    (B U V : Matrix (Fin ell) (Fin ell) ℂ) (z : ℂ)
    (hUV : U * V = 1) (hB : B = U * diagonal μ * V) :
    (2 : ℂ) • B + z • 1 = U * diagonal (fun j => 2 * μ j + z) * V := by
  have hd : diagonal (fun j => 2 * μ j + z) = (2 : ℂ) • diagonal μ + z • 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  rw [hd,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,hUV,hB]

theorem eigenvalue_norm {ell : ℕ} (w : Fin ell → ℂ) (U V : Matrix (Fin ell) (Fin ell) ℂ)
    (hVU : V * U = 1) (j : Fin ell) : ‖w j‖ ≤ ‖U * diagonal w * V‖ := by
  let Pj := P U V j
  have hP : 0 < ‖Pj‖ := lt_of_lt_of_le zero_lt_one (by simpa [Pj,P_fin] using one_le_basisProjector_norm U V hVU j)
  have he := congrArg (fun M : Matrix (Fin ell) (Fin ell) ℂ => ‖M‖) (child_projectors U V w hVU j)
  rw [norm_smul] at he
  apply (mul_le_mul_iff_left₀ hP).mp
  exact he.symm.le.trans (Matrix.l2_opNorm_mul _ _)

theorem child_sum_ge_one {ell : ℕ} (he : 0 < ell) (U V : Matrix (Fin ell) (Fin ell) ℂ)
    (hVU : V * U = 1) : 1 ≤ ∑ j, ‖P U V j‖ := by
  let j : Fin ell := ⟨0, he⟩
  have hj := one_le_basisProjector_norm U V hVU j
  rw [← P_fin] at hj
  exact hj.trans (Finset.single_le_sum (f := fun k => ‖P U V k‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j))

/-- One nonterminal global assembly stage, assuming the local procedure,
the adapted retained eigenspace, and the recursive child have supplied their
stated certificates. The returned indices are the actual bounded lattice
coordinates, and all conclusions refer to the same output matrix and basis. -/
theorem nonterminal_stage {p ell n L : ℕ} (hn : p + ell = n) (he : 0 < ell)
    (v : Fin p → ℂ) (μ : Fin ell → ℂ)
    (A S J : Matrix (Fin p ⊕ Fin ell) (Fin p ⊕ Fin ell) ℂ)
    (G X W : Matrix (Fin p) (Fin p) ℂ) (H B U V : Matrix (Fin ell) (Fin ell) ℂ)
    (C : Matrix (Fin p) (Fin ell) ℂ) (R : Fin p → Matrix (Fin p) (Fin ell) ℂ)
    (σ τ : Fin p → ℝ) (t δ Q Mc : ℝ) (hδ : 0 < δ) (hd : δ < 1/2)
    (hQ : 1 ≤ Q) (hlog : 64 * (n : ℝ) ≤ δ * 2^L) (hsl : L+17 ≤ 3*L)
    (hSJ : S*J = 1) (hJS : J*S = 1) (hcond : ‖S‖*‖J‖ ≤ 1.02)
    (hold : ‖S * fromBlocks G C 0 H * J - A‖ < δ/3)
    (hH : ‖H‖ ≤ 1.02*(1+δ/3)) (hG : G = X*diagonal v*W) (hXW : X*W = 1) (hWX : W*X = 1)
    (hchild : ‖B - (1/2:ℂ) • H‖ < δ/64) (hB : B = U*diagonal μ*V) (hUV : U*V = 1) (hVU : V*U = 1)
    (hμ : ∀ i j, i ≠ j → 1 ≤ Mc * ‖μ i - μ j‖)
    (hv : ∀ i, ‖v i‖ ≤ 2) (hσ : ∀ i, 0 ≤ σ i) (hσ4 : ∀ i, σ i ≤ 4)
    (hpair : ∀ i j, i ≠ j → σ i ≤ dist (v i) (v j)) (hqσ : ∀ i, 1 ≤ Q*σ i)
    (hτ : ∀ i, σ i ≤ τ i ∧ τ i ≤ 2*σ i) (ht : Real.sqrt ell ≤ t) (ht' : t ≤ 2 * Real.sqrt ell)
    (hOld : ∀ i, let O := fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)
      O * fromBlocks G C 0 H = v i • O)
    (hcut : ∀ i, ‖fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤ 1.02*Q*σ i) :
    ∃ a b : ℤ, |a| ≤ (256:ℤ)*n ∧ |b| ≤ (256:ℤ)*n ∧
      let γ := δ/(1048576*n)
      let z : ℂ := ⟨γ*a,γ*b⟩
      let w := fun j => 2 * μ j + z
      let vals := Sum.elim v w
      let K := W * C * U
      let D : Matrix (Fin p) (Fin ell) ℂ := fun i j => K i j / (w j - v i)
      let Y := S * fromBlocks X (X*D) 0 U
      let Z := fromBlocks W (-(D*V)) 0 V * J
      let M := S * fromBlocks G C 0 ((2:ℂ) • B + z • 1) * J
      ‖M-A‖ < δ ∧ Y*Z = 1 ∧ Z*Y = 1 ∧ M = Y * diagonal vals * Z ∧
      Function.Injective vals ∧
      (∀ i k, i ≠ k → 1 / ‖vals i - vals k‖ ≤ max Q (max (Mc/2) (1048576*n/δ))) ∧
      (∑ k, ‖P Y Z k‖) ≤ 262144 * Q * Real.sqrt ((n:ℝ)*L) * ∑ j, ‖P U V j‖ := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hQ0 : 0 ≤ Q := by linarith
  have hp : p ≤ n := by omega
  have pack := NLARootAssemblyGapPacking.gap_packing hp v σ hσ hσ4 hv hpair
  obtain ⟨a,b,ha,hb,hsmall,had⟩ := NLARootAssemblyAdaptiveGrid.exists_adaptive_shift
    hn he v (fun j => 2*μ j) σ τ t δ hδ hσ hτ ht ht' pack.1
  refine ⟨a,b,ha,hb,?_⟩
  intro γ z w vals K D Y Z M
  let Hnew := (2:ℂ) • B + z • 1
  have hHb : Hnew = U * diagonal w * V := doubled_shifted_basis μ B U V z hUV hB
  have hΔ : ‖Hnew-H‖ < 33*δ/1024 := NLARootAssemblyPerturbation.trailing_error H B z δ hchild hsmall
  have herr := NLARootAssemblyPerturbation.assembly_error A S J G C H Hnew δ hδ hd hold hcond hH hΔ
  have hlo (i j) : δ/(1048576*n) ≤ ‖v i - w j‖ := by
    calc δ/(1048576*n) = δ/1048576 * (1/(n:ℝ)) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (had i j)
  have hsep (i j) : v i ≠ w j := sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < δ/(1048576*n)).trans_le (hlo i j)))
  have hsyl := NLARootAssemblyBlocks.sylvester_assembly v w G X W Hnew U V C hXW hWX hUV hVU hG hHb hsep
  let Yt := fromBlocks X (X*D) 0 U
  let Zt := fromBlocks W (-(D*V)) 0 V
  have hsyl' : Yt*Zt = 1 ∧ Zt*Yt = 1 ∧ fromBlocks G C 0 Hnew = Yt * diagonal vals * Zt := by
    have hYL : fromBlocks X 0 0 U * fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) D 0
        (1 : Matrix (Fin ell) (Fin ell) ℂ) = Yt := by rw [fromBlocks_multiply]; simp [Yt]
    have hZR : fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (-D) 0 (1 : Matrix (Fin ell) (Fin ell) ℂ) *
        fromBlocks W 0 0 V = Zt := by rw [fromBlocks_multiply]; simp [Zt,Matrix.neg_mul]
    dsimp only at hsyl
    rw [hYL, hZR] at hsyl
    exact hsyl
  have iy : Y*Z = 1 := by
    calc _ = S * (Yt*Zt) * J := by simp only [Y,Z,Yt,Zt,Matrix.mul_assoc]
         _ = _ := by rw [hsyl'.1,Matrix.mul_one,hSJ]
  have iz : Z*Y = 1 := by
    calc _ = Zt * (J*S) * Yt := by simp only [Y,Z,Yt,Zt,Matrix.mul_assoc]
         _ = _ := by rw [hJS,Matrix.mul_one,hsyl'.2.1]
  have idg : M = Y*diagonal vals*Z := by
    change S * fromBlocks G C 0 Hnew * J = _
    rw [hsyl'.2.2]; simp only [Y,Z,Yt,Zt,Matrix.mul_assoc]
  have hcross (i j) : 1 ≤ (1048576*n/δ) * ‖v i - (2*μ j + z)‖ := by
    have t := mul_le_mul_of_nonneg_left (hlo i j) (by positivity : 0 ≤ (1048576*n/δ))
    have hident : (1048576*n/δ) * (δ/(1048576*n)) = 1 := by field_simp
    rw [hident] at t; exact t
  have hlead (i j) (hij : i≠j) : 1 ≤ Q * ‖v i-v j‖ := by
    have := hpair i j hij
    rw [dist_eq_norm] at this
    exact (hqσ i).trans (mul_le_mul_of_nonneg_left this hQ0)
  have hgap := NLARootAssemblyBlocks.recursive_pair_gap v μ z Q Mc (1048576*n/δ) hlead hμ hcross
  refine ⟨herr.1,iy,iz,idg,hgap.1,hgap.2,?_⟩
  let F := 1048576 * Real.sqrt ell / δ + 21 * Real.sqrt ((n:ℝ)*L)
  let old := ∑ i, ‖fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖
  let ch := ∑ j, ‖P U V j‖
  have hf (j : Fin ell) : (∑ i, σ i / ‖v i - w j‖) ≤ F := by
    apply NLARootAssemblyWeightedResolvent.weighted_resolvent hp (by omega) he v σ (w j) δ hδ hσ hpair
      (fun i => had i j) _ hlog hsl
    intro i
    have hew : ‖w j‖ ≤ ‖Hnew‖ := by rw [hHb]; exact eigenvalue_norm w U V hVU j
    linarith [norm_sub_le (v i) (w j),hv i,herr.2,hew]
  have hout := actual_projector_recurrence v w G X W H (Hnew-H) U V C R S J σ (1.02*Q) F
    (by positivity) hsep hUV hVU (by rw [show H + (Hnew-H) = Hnew by abel, hHb]) hOld hcut hf
  have hS : old ≤ 8*(1.02*Q)*Real.sqrt n := by
    calc old ≤ ∑ i, (1.02*Q)*σ i := Finset.sum_le_sum fun i _ => hcut i
         _ ≤ _ := by
           rw [← Finset.mul_sum]
           nlinarith only [mul_le_mul_of_nonneg_left (pack.2.1.trans pack.2.2) (by positivity : 0 ≤ 1.02*Q)]
  have hsum : (∑ k, ‖P Y Z k‖) ≤ 1.02 * (old + (1+old+2*‖Hnew-H‖*(1.02*Q)*F)*ch) := by
    apply hout.trans
    apply mul_le_mul_of_nonneg_right hcond
    have hOld0 : 0 ≤ old := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hch0 : 0 ≤ ch := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hF0 : 0 ≤ F := by dsimp [F]; positivity
    positivity
  exact NLARootAssemblyRecurrence.projector_stage
    (by exact_mod_cast (show 1 ≤ n by omega)) (by exact_mod_cast (show 1 ≤ L by omega))
    (Nat.cast_nonneg _) (by exact_mod_cast (show ell ≤ n by omega)) hδ hd hQ
    (child_sum_ge_one he U V hVU) (norm_nonneg _) hΔ.le hS le_rfl hsum

end NLARootAssemblyStage

end
