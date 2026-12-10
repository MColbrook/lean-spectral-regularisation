module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedOutcomeWork

@[expose] public section

/-! Pure consequences of the actual strong query postcondition. One injected
unit-disk root bounds the shell's outer radius; no EndpointSpec lower-bound
argument or prepared geometric witness is added. These lemmas assert no code. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedShellBounds
open DeterministicSpectralRegularisation NLAAnnulusCountNormalizedOutcome

theorem thin_shell_data {m B g h : ℕ} (r : Fin m→ℝ) (cap : ℝ) (s : MachineState)
    (hOutcome : GeometricOutcome m B g h r cap s) (hThin : s.indices 3=0) :
    0<s.registers 0 ∧ s.registers 0≤s.registers 1 ∧
      s.registers 1≤(1+1/(2:ℝ)^18)*s.registers 0 ∧
      ∃ f : Fin (h-g+2)→Fin m,Function.Injective f ∧
        ∀ j,s.registers 0≤r (f j) ∧ r (f j)≤s.registers 1 := by
  rcases hOutcome with hs|hc|hk
  · rcases hs with ⟨_,_,hLo,hLe,hWidth,_,f,hInj,hShell⟩
    exact ⟨hLo,hLe,hWidth,f,hInj,hShell⟩
  · rcases hc with ⟨k,_,_,hFlag,_⟩
    omega
  · rcases hk with ⟨k,_,_,hFlag,_⟩
    omega

theorem shell_outer_radius_bound {m B g h : ℕ} (roots : Fin m→ℂ)
    (c : ℂ) (cap : ℝ) (s : MachineState) (hUnit : ∀ i,‖roots i‖≤1)
    (hOutcome : GeometricOutcome m B g h (fun i=>‖roots i-c‖) cap s)
    (hThin : s.indices 3=0) :
    0<s.registers 1 ∧ s.registers 1≤(1+1/(2:ℝ)^18)*(1+‖c‖) := by
  obtain ⟨hLo,hLe,hWidth,f,_,hShell⟩:=thin_shell_data _ cap s hOutcome hThin
  let j : Fin (h-g+2):=⟨0,by omega⟩
  have hDistance : ‖roots (f j)-c‖≤1+‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (hUnit (f j)) le_rfl)
  have hLower : s.registers 0≤1+‖c‖ := (hShell j).1.trans hDistance
  exact ⟨hLo.trans_le hLe,hWidth.trans
    (mul_le_mul_of_nonneg_left hLower (by positivity))⟩

theorem shell_outer_radius_le_five {m B g h : ℕ} (roots : Fin m→ℂ)
    (c : ℂ) (cap : ℝ) (s : MachineState) (hUnit : ∀ i,‖roots i‖≤1)
    (hC : ‖c‖≤3)
    (hOutcome : GeometricOutcome m B g h (fun i=>‖roots i-c‖) cap s)
    (hThin : s.indices 3=0) : 0<s.registers 1 ∧ s.registers 1≤5 := by
  obtain ⟨hPos,hBound⟩:=shell_outer_radius_bound roots c cap s hUnit hOutcome hThin
  refine ⟨hPos,?_⟩
  norm_num at hBound
  nlinarith

theorem shell_offsets_norm_le_sixteen {m B g h : ℕ} (roots : Fin m→ℂ)
    (c : ℂ) (cap : ℝ) (s : MachineState) (hUnit : ∀ i,‖roots i‖≤1)
    (hC : ‖c‖≤3)
    (hOutcome : GeometricOutcome m B g h (fun i=>‖roots i-c‖) cap s)
    (hThin : s.indices 3=0) :
    ‖c+((2*s.registers 1:ℝ):ℂ)‖≤16 ∧
      ‖c+Complex.I*((2*s.registers 1:ℝ):ℂ)‖≤16 := by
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

theorem captured_unit_centre_norm_le_three (w Y : ℂ) (r R : ℝ)
    (hUnit : ‖w‖≤1) (hr : r≤5) (hR : R≤r/100) (hCapture : ‖w-Y‖≤R) :
    ‖Y‖≤3 := by
  have hNorm : ‖Y‖≤‖w-Y‖+‖w‖ := by
    have h:=norm_add_le (Y-w) w
    rw [sub_add_cancel,norm_sub_rev] at h
    exact h
  linarith

end NLAAnnulusCountNormalizedShellBounds
end
