module

public import SpectralRegularisation.Implementation.RootShellMassWork
public import SpectralRegularisation.Implementation.AnnulusTargetCountsWork
public import SpectralRegularisation.Implementation.AnnulusTriageOutcomeWork
public import SpectralRegularisation.Implementation.ThreeShellDisplacementWork

@[expose] public section

/-! Large-degree common-shell mass, with multiplicity and independently ordered
root lists. All memberships are derived from the actual query postcondition.
The existing occurrence-alignment proof uses Mathlib's polynomial factorization
and finite-cardinality lemmas; the disk calculation reuses the checked
three-shell geometry. These are mathematical consequences, not a large-degree
RAM controller or a supplied runtime root-list interface. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusMass
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTriageOutcome
  NLAAnnulusTargetCounts NLARootSplitNumerics NLARootShellMass
  NLAThreeShellGeometry NLAThreeShellWidth NLAThreeShellDisplacement
open scoped BigOperators

def inShell (s : MachineState) (c z : ℂ) : Prop :=
  s.registers 0 ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ s.registers 1

theorem thin_shell_witness {m B : ℕ} (r : Fin m → ℝ) (cap : ℝ)
    (s : MachineState)
    (h : GeometricOutcome m B (targetLower m) (targetUpper m) r cap s)
    (hThin : s.indices 3=0) :
    0 < s.registers 0 ∧ s.registers 0 ≤ s.registers 1 ∧
      s.registers 1 ≤ (1+1/(2:ℝ)^18)*s.registers 0 ∧
      ∃ f : Fin (targetUpper m-targetLower m+2) → Fin m,
        Function.Injective f ∧ ∀ j,
          s.registers 0 ≤ r (f j) ∧ r (f j) ≤ s.registers 1 := by
  rcases h with hs|hc|hk
  · exact ⟨hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.2⟩
  · obtain ⟨k,_,_,hFlag,_⟩:=hc
    omega
  · obtain ⟨k,_,_,hFlag,_⟩:=hk
    omega

theorem three_thin_common_mass {m B : ℕ} (hm : 200 < m)
    (p : ℂ[X]) (a b0 b1 b2 : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb0 : p=∏ i, (X-C (b0 i)))
    (hb1 : p=∏ i, (X-C (b1 i))) (hb2 : p=∏ i, (X-C (b2 i)))
    (c0 c1 c2 : ℂ) (cap0 cap1 cap2 : ℝ) (s0 s1 s2 : MachineState)
    (h0 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b0 i-c0‖) cap0 s0)
    (h1 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b1 i-c1‖) cap1 s1)
    (h2 : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b2 i-c2‖) cap2 s2)
    (ht0 : s0.indices 3=0) (ht1 : s1.indices 3=0) (ht2 : s2.indices 3=0) :
    m-6*targetLower m+6 ≤ Nat.card {i : Fin m //
      inShell s0 c0 (a i) ∧ inShell s1 c1 (a i) ∧ inShell s2 c2 (a i)} ∧
    22*m ≤ 25*Nat.card {i : Fin m //
      inShell s0 c0 (a i) ∧ inShell s1 c1 (a i) ∧ inShell s2 c2 (a i)} ∧
    derivativeOrder m < Nat.card {i : Fin m //
      inShell s0 c0 (a i) ∧ inShell s1 c1 (a i) ∧ inShell s2 c2 (a i)} := by
  obtain ⟨_,_,_,f0,hf0,hP0⟩:=thin_shell_witness _ cap0 s0 h0 ht0
  obtain ⟨_,_,_,f1,hf1,hP1⟩:=thin_shell_witness _ cap1 s1 h1 ht1
  obtain ⟨_,_,_,f2,hf2,hP2⟩:=thin_shell_witness _ cap2 s2 h2 ht2
  have hCount:=aligned_three_count_lower p a b0 b1 b2 ha hb0 hb1 hb2
    (inShell s0 c0) (inShell s1 c1) (inShell s2 c2)
    f0 f1 f2 hf0 hf1 hf2 hP0 hP1 hP2
  have hArithmetic :
      2*m+(m-6*targetLower m+6) ≤
        (targetUpper m-targetLower m+2)+
        (targetUpper m-targetLower m+2)+(targetUpper m-targetLower m+2) := by
    obtain ⟨hG,hH⟩:=large_targets m hm
    rw [hG,hH]
    unfold upperCount lowerCount
    omega
  have hMass:=large_common_shell_mass m hm
  constructor
  · omega
  · constructor <;> omega

theorem common_shells_in_disk (c z : ℂ) (s0 s1 s2 : MachineState)
    (hL0 : 0 < s0.registers 0) (hL1 : 0 ≤ s1.registers 0)
    (hL2 : 0 ≤ s2.registers 0)
    (h0 : inShell s0 c z)
    (h1 : inShell s1 (c+((2*s0.registers 1:ℝ):ℂ)) z)
    (h2 : inShell s2 (c+Complex.I*((2*s0.registers 1:ℝ):ℂ)) z)
    (hw0 : s0.registers 1 ≤ (1+1/(2:ℝ)^18)*s0.registers 0)
    (hw1 : s1.registers 1 ≤ (1+1/(2:ℝ)^18)*s1.registers 0)
    (hw2 : s2.registers 1 ≤ (1+1/(2:ℝ)^18)*s2.registers 0) :
    ‖z-centre c (s0.registers 1)
      (squaredMidpoint (s0.registers 0) (s0.registers 1))
      (squaredMidpoint (s1.registers 0) (s1.registers 1))
      (squaredMidpoint (s2.registers 0) (s2.registers 1))‖ ≤ s0.registers 1/100 := by
  have hr : 0 < s0.registers 1:=hL0.trans_le (h0.1.trans h0.2)
  have hReal:=real_offset_norm z c (s0.registers 1) hr.le h0.2
  have hImag:=imaginary_offset_norm z c (s0.registers 1) hr.le h0.2
  have hSmall : (1/(2:ℝ)^18) ≤ 1/3:=by norm_num
  exact common_shell_disk z c (s0.registers 1) (1/(2:ℝ)^18)
    (s0.registers 0) (s0.registers 1) (s1.registers 0) (s1.registers 1)
    (s2.registers 0) (s2.registers 1) hr (by positivity) source_width_constant
    hL0.le hL1 hL2 h0 h1 h2 hw0 hw1 hw2 (by linarith)
    (upper_endpoint_le_four _ _ _ _ _ hr.le hL1 h1.1 hReal hw1 hSmall)
    (upper_endpoint_le_four _ _ _ _ _ hr.le hL2 h2.1 hImag hw2 hSmall)

end NLALargeAnnulusMass
end
