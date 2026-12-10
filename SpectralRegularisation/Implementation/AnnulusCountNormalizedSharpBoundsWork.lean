module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedShellBoundsWork

@[expose] public section

/-! The sharper offset estimate keeps the final circle radius below the
paper's bound, while the query's looser centre ABI remains satisfied. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedSharpBounds
open DeterministicSpectralRegularisation NLAAnnulusCountNormalizedOutcome
  NLAAnnulusCountNormalizedShellBounds

theorem shell_offsets_norm_le_thirteen {m B g h : ℕ} (roots : Fin m→ℂ)
    (c : ℂ) (cap : ℝ) (s : MachineState) (hUnit : ∀ i,‖roots i‖≤1)
    (hC : ‖c‖≤3)
    (hOutcome : GeometricOutcome m B g h (fun i=>‖roots i-c‖) cap s)
    (hThin : s.indices 3=0) :
    ‖c+((2*s.registers 1:ℝ):ℂ)‖≤13 ∧
      ‖c+Complex.I*((2*s.registers 1:ℝ):ℂ)‖≤13 := by
  obtain ⟨hPos,hBound⟩:=shell_outer_radius_le_five roots c cap s hUnit hC hOutcome hThin
  have hReal : ‖((2*s.registers 1:ℝ):ℂ)‖=2*s.registers 1 := by
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (by norm_num) hPos.le)
  have hImag : ‖Complex.I*((2*s.registers 1:ℝ):ℂ)‖=2*s.registers 1 := by
    rw [norm_mul,Complex.norm_I,one_mul,hReal]
  constructor
  · have h:=norm_add_le c ((2*s.registers 1:ℝ):ℂ)
    rw [hReal] at h
    linarith
  · have h:=norm_add_le c (Complex.I*((2*s.registers 1:ℝ):ℂ))
    rw [hImag] at h
    linarith

theorem circle_cap_le_fourteen (c : ℂ) (eta : ℝ) (hC : ‖c‖≤13)
    (hEta : eta≤1/8) : max (1+‖c‖) (4*eta)≤14 := by
  apply max_le <;> linarith

theorem actual_circle_cap_le_fourteen (c : ℂ) (B : ℕ) (hC : ‖c‖≤13) :
    max (1+‖c‖) (4*NLARootRadiusEndpoints.threshold B)≤14 := by
  apply circle_cap_le_fourteen c _ hC
  have hPow : (1/2:ℝ)^B≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold NLARootRadiusEndpoints.threshold
  rw [pow_add]
  norm_num
  linarith

end NLAAnnulusCountNormalizedSharpBounds
end
