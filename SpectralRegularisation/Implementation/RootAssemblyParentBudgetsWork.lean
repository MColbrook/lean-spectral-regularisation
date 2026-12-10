module


public import SpectralRegularisation.Implementation.RootAssemblyParentEvaluatedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
 NLARootAssemblyChildReceiver NLARootAssemblyPrivateReturn
open scoped Matrix.Norms.L2Operator

/-- The measured stage parameters satisfy both dyadic side conditions at
the level actually produced by the fixed ordinary-word selector. -/
theorem stored_budgets {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hd : 0<δ) (hu : δ<1/2) :
    64*(n:ℝ)≤δ*(2:ℝ)^(s.indices 91010) ∧ s.indices 91010+17≤3*s.indices 91010 ∧ 1≤s.registers 114001 := by
  have level:=p.level_cover
  rw [res.parameter_n,res.parameter_delta,res.parameter_L] at level
  have cov:64*(n:ℝ)≤δ*(2:ℝ)^(s.indices 91010):=by
    simpa only [mul_comm δ] using (div_le_iff₀ hd).mp level
  have nr : (2:ℝ)≤n:=by exact_mod_cast hn
  have range : 9≤s.indices 91010 := by
    by_contra! h
    have low: (2:ℝ)^(s.indices 91010) ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
    have upper:=mul_le_mul_of_nonneg_left low hd.le
    norm_num at upper
    linarith
  have rad:=radius_small p
  rw [res.parameter_delta] at rad
  have rr : p.radius<1:=by norm_num at rad;linarith
  have pos:=p.radius_positive
  refine ⟨cov,by omega,?_⟩
  rw [res.threshold]
  split_ifs
  · unfold Qterm
    apply (le_div_iff₀ pos).mpr
    norm_num
    linarith
  · unfold NLARootLocalStagePotential.Q M
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pos).mpr
    rw [res.parameter_n]
    norm_num
    linarith

/-- The actual finite child spectrum supplies its own reciprocal-gap constant,
including the scalar case where the pair constraint is vacuous. -/
theorem child_pair_bound {d : ℕ} (X : CMatrix d) (δ : ℝ) (o : Output d) (child : Eigensystem X δ o) :
    ∀ i j:Fin d,i≠j → 1≤(1/spectralGap (X+o.perturbation))*‖o.eigenvalues i-o.eigenvalues j‖ := by
  intro i j ne
  have hd:2≤d:=by
    by_contra! h
    apply ne
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  obtain ⟨pos,_,lower⟩:=spectralGap_is_positive_minimum hd (X+o.perturbation) o.eigenbasis
    o.inverseEigenbasis o.eigenvalues child.leftInverse child.factorization child.simple
  rw [one_div,← div_eq_inv_mul]
  exact (le_div_iff₀ pos).mpr (by simpa using lower i j ne)

end NLARootAssemblyGridOrigin
end
