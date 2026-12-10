module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedShellBoundsWork
public import SpectralRegularisation.Implementation.LargeAnnulusDiskMassWork
public import SpectralRegularisation.Implementation.LargeAnnulusContractionWork

@[expose] public section

/-! Pure interpretation of the strong normalized query outcome. The disk and
contraction estimates reuse ROOT's checked Geometry13 statements, recompiled
byte-identically in the canonical dependency view. No executed controller is
asserted here. All root occurrences, including repetitions, are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedGeometry
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTargetCounts
  NLAAnnulusCountNormalizedOutcome NLAAnnulusCountNormalizedShellBounds
  NLALargeAnnulusDiskMass
open scoped BigOperators

theorem three_thin_geometry {m B : ℕ} (hm : 200 < m)
    (p : ℂ[X]) (a b0 b1 b2 : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb0 : p=∏ i, (X-C (b0 i)))
    (hb1 : p=∏ i, (X-C (b1 i))) (hb2 : p=∏ i, (X-C (b2 i)))
    (hUnit : ∀ i, ‖a i‖≤1) (hUnit0 : ∀ i, ‖b0 i‖≤1)
    (c : ℂ) (hC : ‖c‖≤3) (cap0 cap1 cap2 : ℝ) (s0 s1 s2 : MachineState)
    (h0 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b0 i-c‖) cap0 s0)
    (h1 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b1 i-(c+((2*s0.registers 1:ℝ):ℂ))‖) cap1 s1)
    (h2 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b2 i-(c+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖) cap2 s2)
    (ht0 : s0.indices 3=0) (ht1 : s1.indices 3=0) (ht2 : s2.indices 3=0) :
    let Y := queryCentre c s0 s1 s2
    0<s0.registers 1 ∧ s0.registers 1≤5 ∧
      ‖c+((2*s0.registers 1:ℝ):ℂ)‖≤16 ∧
      ‖c+Complex.I*((2*s0.registers 1:ℝ):ℂ)‖≤16 ∧
      ‖Y‖≤3 ∧
      m-6*targetLower m+6 ≤ Nat.card {i : Fin m // ‖a i-Y‖≤s0.registers 1/100} ∧
      22*m ≤ 25*Nat.card {i : Fin m // ‖a i-Y‖≤s0.registers 1/100} ∧
      NLARootSplitNumerics.derivativeOrder m <
        Nat.card {i : Fin m // ‖a i-Y‖≤s0.registers 1/100} ∧
      s0.registers 1/2≤‖Y-c‖ ∧ ‖Y-c‖≤2*s0.registers 1 := by
  classical
  dsimp only
  obtain ⟨hr,hCount,hMass,hDerivative,hMoveLo,hMoveHi⟩ :=
    three_thin_disk_mass hm p a b0 b1 b2 ha hb0 hb1 hb2 c cap0 cap1 cap2 s0 s1 s2
      (forget_count _ _ _ _ _ _ _ h0) (forget_count _ _ _ _ _ _ _ h1)
      (forget_count _ _ _ _ _ _ _ h2) ht0 ht1 ht2
  obtain ⟨_,hrFive⟩ := shell_outer_radius_le_five b0 c cap0 s0 hUnit0 hC h0 ht0
  obtain ⟨hOffsetRe,hOffsetIm⟩ :=
    shell_offsets_norm_le_sixteen b0 c cap0 s0 hUnit0 hC h0 ht0
  let S := {i : Fin m // ‖a i-queryCentre c s0 s1 s2‖≤s0.registers 1/100}
  have hCard : 0<Nat.card S := Nat.zero_le _ |>.trans_lt hDerivative
  letI : Fintype S := Fintype.ofFinite S
  have hNonempty : Nonempty S := Fintype.card_pos_iff.mp (by
    simpa only [Nat.card_eq_fintype_card] using hCard)
  obtain ⟨i⟩ := hNonempty
  have hY : ‖queryCentre c s0 s1 s2‖≤3 :=
    captured_unit_centre_norm_le_three (a i.val) (queryCentre c s0 s1 s2)
      (s0.registers 1) (s0.registers 1/100) (hUnit i.val) hrFive le_rfl i.property
  exact ⟨hr,hrFive,hOffsetRe,hOffsetIm,hY,hCount,hMass,hDerivative,hMoveLo,hMoveHi⟩

theorem next_thin_shell_contracts {m B : ℕ} (hm : 200 < m)
    (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i)))
    (Y : ℂ) (r cap : ℝ) (hr : 0<r) (s : MachineState)
    (hMass : 22*m≤25*Nat.card {i : Fin m // ‖a i-Y‖≤r/100})
    (hQuery : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b i-Y‖) cap s) (hThin : s.indices 3=0) :
    0<s.registers 1 ∧ s.registers 1≤r/50 := by
  exact NLALargeAnnulusContraction.next_thin_shell_contracts hm p a b ha hb Y r cap hr s
    hMass (forget_count _ _ _ _ _ _ _ hQuery) hThin

end NLAAnnulusCountNormalizedGeometry
end
