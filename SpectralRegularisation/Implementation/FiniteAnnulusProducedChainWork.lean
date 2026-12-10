module

public import SpectralRegularisation.Implementation.FiniteAnnulusChainGeometryWork

@[expose] public section

/-! Finite consequences of the produced iteration postconditions. Root's
actual iteration discharges mass, Contractive and ForcedProgress locally.
Every premise below is restricted to j<J; no unexecuted query is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLAFiniteAnnulusProducedChain
open NLAFiniteAnnulusChainGeometry

theorem contraction_of_produced_mass (J m : ℕ) (a : Fin m→ℂ)
    (c : ℕ→ℂ) (r : ℕ→ℝ)
    (hPos : ∀ j,j<J → 0<r j)
    (hMass : ∀ j,j<J →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c (j+1)‖≤r j/100})
    (hContractive : ∀ j,j<J → ∀ R : ℝ,0<R →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c j‖≤R} → r j/100≤R/50) :
    ∀ j,j+1<J → r (j+1)≤r j/50 := by
  intro j hj
  have hp:=hPos j (by omega)
  have hc:=hContractive (j+1) hj (r j/100) (by positivity) (hMass j (by omega))
  linarith

theorem initial_radius_large_of_produced_progress (J m : ℕ) (hJ : 2≤J)
    (a : Fin m→ℂ) (c : ℕ→ℂ) (r : ℕ→ℝ) (tag : ℕ→ℕ) (eta : ℝ)
    (hMass : ∀ j,j<J →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c (j+1)‖≤r j/100})
    (hProgress : ∀ j,j<J → ∀ R : ℝ,
      22*m≤25*Nat.card {i : Fin m // ‖a i-c j‖≤R/100} →
      R≤50*eta → tag j≠0)
    (hThin : ∀ j,j<J → tag j=0) : 50*eta<r 0 := by
  by_contra h
  have hp:=hProgress 1 (by omega) (r 0) (hMass 0 (by omega)) (le_of_not_gt h)
  exact hp (hThin 1 (by omega))

theorem source_terminal_parameters (s m : ℕ) (hs : 0<s)
    (a : Fin m→ℂ) (c : ℕ→ℂ) (r : ℕ→ℝ) (tag : ℕ→ℕ) (eta : ℝ)
    (hPos : ∀ j,j<2+Nat.clog 2 (100*s) → 0<r j)
    (hBounds : ∀ j,j<2+Nat.clog 2 (100*s) →
      r j/2≤‖c (j+1)-c j‖ ∧ ‖c (j+1)-c j‖≤2*r j)
    (hMass : ∀ j,j<2+Nat.clog 2 (100*s) →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c (j+1)‖≤r j/100})
    (hContractive : ∀ j,j<2+Nat.clog 2 (100*s) → ∀ R : ℝ,0<R →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c j‖≤R} → r j/100≤R/50)
    (hProgress : ∀ j,j<2+Nat.clog 2 (100*s) → ∀ R : ℝ,
      22*m≤25*Nat.card {i : Fin m // ‖a i-c j‖≤R/100} →
      R≤50*eta → tag j≠0)
    (hThin : ∀ j,j<2+Nat.clog 2 (100*s) → tag j=0) :
    50*eta<r 0 ∧ 0≤r (2+Nat.clog 2 (100*s)-1)/100 ∧
      r 0/3<‖c (2+Nat.clog 2 (100*s))-c 0‖ ∧
      (s:ℝ)*(r (2+Nat.clog 2 (100*s)-1)/100)≤r 0/100 := by
  have hJ : 2≤2+Nat.clog 2 (100*s) := by omega
  have hCon:=contraction_of_produced_mass _ m a c r hPos hMass hContractive
  obtain ⟨hMove,hRadius⟩:=source_prefix_terminal_geometry s hs c r
    (hPos 0 (by omega)) (fun j hj=>(hPos j hj).le)
    (hBounds 0 (by omega)).1 (fun j hj=>(hBounds j hj).2) hCon
  exact ⟨initial_radius_large_of_produced_progress _ m hJ a c r tag eta hMass hProgress hThin,
    div_nonneg (hPos _ (by omega)).le (by norm_num),hMove,hRadius⟩

theorem capture_of_produced_high_mass (J m ell s : ℕ) (hJ : 0<J)
    (a : Fin m→ℂ) (z : ℂ) (c : ℕ→ℂ) (r : ℕ→ℝ)
    (hPos : ∀ j,j<J → 0<r j)
    (hHighMass : ∀ j,j<J →
      ell<Nat.card {i : Fin m // ‖a i-c (j+1)‖≤r j/100})
    (hCommon : ∀ Y : ℂ,∀ R : ℝ,0≤R →
      ell<Nat.card {i : Fin m // ‖a i-Y‖≤R} → ‖z-Y‖≤(s:ℝ)*R) :
    ‖z-c J‖≤(s:ℝ)*(r (J-1)/100) := by
  have hl : J-1+1=J := by omega
  have h:=hCommon (c (J-1+1)) (r (J-1)/100)
    (div_nonneg (hPos _ (by omega)).le (by norm_num)) (hHighMass _ (by omega))
  simpa only [hl] using h

end NLAFiniteAnnulusProducedChain
end
