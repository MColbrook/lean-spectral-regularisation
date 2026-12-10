module

public import SpectralRegularisation.Implementation.LargeAnnulusMassWork

@[expose] public section

/-! The computed three-shell centre contains more root occurrences than the
high derivative order. Independent factorization orders and repeated roots
are handled by the occurrence-permutation theorem. This specializes the
checked shell disk calculation; it does not supply the large search loop,
the derivative root capture theorem, or a factor-recovery routine. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusDiskMass
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTriageOutcome
  NLAAnnulusTargetCounts NLARootSplitNumerics NLARootShellMass
  NLALargeAnnulusMass NLAThreeShellGeometry NLAThreeShellWidth
  NLAThreeShellDisplacement
open scoped BigOperators

def queryCentre (c : ℂ) (s0 s1 s2 : MachineState) : ℂ :=
  centre c (s0.registers 1)
    (squaredMidpoint (s0.registers 0) (s0.registers 1))
    (squaredMidpoint (s1.registers 0) (s1.registers 1))
    (squaredMidpoint (s2.registers 0) (s2.registers 1))

theorem three_thin_disk_mass {m B : ℕ} (hm : 200 < m)
    (p : ℂ[X]) (a b0 b1 b2 : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb0 : p=∏ i, (X-C (b0 i)))
    (hb1 : p=∏ i, (X-C (b1 i))) (hb2 : p=∏ i, (X-C (b2 i)))
    (c : ℂ) (cap0 cap1 cap2 : ℝ) (s0 s1 s2 : MachineState)
    (h0 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b0 i-c‖) cap0 s0)
    (h1 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b1 i-(c+((2*s0.registers 1:ℝ):ℂ))‖) cap1 s1)
    (h2 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b2 i-(c+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖) cap2 s2)
    (ht0 : s0.indices 3=0) (ht1 : s1.indices 3=0) (ht2 : s2.indices 3=0) :
    0 < s0.registers 1 ∧
    m-6*targetLower m+6 ≤ Nat.card {i : Fin m //
      ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} ∧
    22*m ≤ 25*Nat.card {i : Fin m //
      ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} ∧
    derivativeOrder m < Nat.card {i : Fin m //
      ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} ∧
    s0.registers 1/2 ≤ ‖queryCentre c s0 s1 s2-c‖ ∧
      ‖queryCentre c s0 s1 s2-c‖ ≤ 2*s0.registers 1 := by
  classical
  obtain ⟨hL0,hOrd0,hW0,_⟩:=thin_shell_witness _ cap0 s0 h0 ht0
  obtain ⟨hL1,_,hW1,_⟩:=thin_shell_witness _ cap1 s1 h1 ht1
  obtain ⟨hL2,_,hW2,_⟩:=thin_shell_witness _ cap2 s2 h2 ht2
  have hr : 0 < s0.registers 1:=hL0.trans_le hOrd0
  let P0 : ℂ → Prop:=inShell s0 c
  let P1 : ℂ → Prop:=inShell s1 (c+((2*s0.registers 1:ℝ):ℂ))
  let P2 : ℂ → Prop:=inShell s2 (c+Complex.I*((2*s0.registers 1:ℝ):ℂ))
  have hMass:=three_thin_common_mass hm p a b0 b1 b2 ha hb0 hb1 hb2
    c (c+((2*s0.registers 1:ℝ):ℂ))
    (c+Complex.I*((2*s0.registers 1:ℝ):ℂ)) cap0 cap1 cap2 s0 s1 s2
    h0 h1 h2 ht0 ht1 ht2
  have hDisk (i : Fin m) (h : P0 (a i) ∧ P1 (a i) ∧ P2 (a i)) :
      ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100 :=
    common_shells_in_disk c (a i) s0 s1 s2 hL0 hL1.le hL2.le
      h.1 h.2.1 h.2.2 hW0 hW1 hW2
  have hCard : Nat.card {i : Fin m // P0 (a i) ∧ P1 (a i) ∧ P2 (a i)} ≤
      Nat.card {i : Fin m // ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} := by
    let f : {i : Fin m // P0 (a i) ∧ P1 (a i) ∧ P2 (a i)} →
        {i : Fin m // ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} :=
      fun i => ⟨i.val,hDisk i.val i.property⟩
    have hf : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      exact congrArg (fun t : {i : Fin m //
        ‖a i-queryCentre c s0 s1 s2‖ ≤ s0.registers 1/100} => t.val) h
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf
  obtain ⟨i,hi⟩:=positive_common_occurrence a P0 P1 P2 (by
    change 0 < Nat.card {i : Fin m //
      inShell s0 c (a i) ∧
      inShell s1 (c+((2*s0.registers 1:ℝ):ℂ)) (a i) ∧
      inShell s2 (c+Complex.I*((2*s0.registers 1:ℝ):ℂ)) (a i)}
    omega)
  have hMove:=centre_displacement (a i) c (queryCentre c s0 s1 s2)
    (s0.registers 1) (s0.registers 0) (1/(2:ℝ)^18) hr hL0.le hi.1 hW0
    source_width_constant (hDisk i hi)
  exact ⟨hr,hMass.1.trans hCard,hMass.2.1.trans (Nat.mul_le_mul_left 25 hCard),
    hMass.2.2.trans_le hCard,hMove⟩

end NLALargeAnnulusDiskMass
end
