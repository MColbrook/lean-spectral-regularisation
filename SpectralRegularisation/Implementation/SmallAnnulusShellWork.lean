module

public import SpectralRegularisation.Implementation.RootMeanAlgebraWork
public import SpectralRegularisation.Implementation.AnnulusTriageOutcomeWork

@[expose] public section

/-! Geometry for the three actual bounded-degree query outputs. The root
orders may differ between calls, including repeated roots. The semantic
shell conclusions are obtained from GeometricOutcome, not supplied root
memberships. Execution of the two offset calls and their branch controller
is a separate obligation. Reuses the checked occurrence-permutation and
three-shell mean lemmas with their Mathlib attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusShell
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTriageOutcome
  NLARootShellMass NLARootMeanAlgebra NLARootOccurrenceAlignment
open scoped BigOperators

theorem thin_all_roots (m B : ℕ) (hm : 2 ≤ m) (r : Fin m → ℝ)
    (cap : ℝ) (s : MachineState)
    (h : GeometricOutcome m B 1 (m-1) r cap s) (hThin : s.indices 3=0) :
    0 < s.registers 0 ∧ s.registers 0 ≤ s.registers 1 ∧
      s.registers 1 ≤ (1+1/(2:ℝ)^18)*s.registers 0 ∧
      ∀ i, s.registers 0 ≤ r i ∧ r i ≤ s.registers 1 := by
  rcases h with hs|hc|hk
  · refine ⟨hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩
    intro i
    exact hs.2.2.2.2.2.1 i (by omega) (by omega)
  · obtain ⟨k,_,_,hFlag,_⟩:=hc
    omega
  · obtain ⟨k,_,_,hFlag,_⟩:=hk
    omega

theorem thin_upper_le_four_at_mean {m B : ℕ} (hm : 2 ≤ m) (a : Fin m → ℂ)
    (hUnit : ∀ i, ‖a i‖ ≤ 1) (cap : ℝ) (s : MachineState)
    (h : GeometricOutcome m B 1 (m-1) (fun i => ‖a i-rootMean a‖) cap s)
    (hThin : s.indices 3=0) : s.registers 1 ≤ 4 := by
  obtain ⟨_,_,hRatio,hAll⟩:=thin_all_roots m B hm _ cap s h hThin
  let i : Fin m:=⟨0,by omega⟩
  have hMean : ‖rootMean a‖ ≤ 1:=mean_norm_le_one a (by omega) hUnit
  have hDist : ‖a i-rootMean a‖ ≤ 2:=
    (norm_sub_le (a i) (rootMean a)).trans (by linarith [hUnit i])
  have hLower : s.registers 0 ≤ 2:=(hAll i).1.trans hDist
  norm_num at hRatio
  nlinarith only [hRatio,hLower]

theorem offset_centres_norm_le_nine {m B : ℕ} (hm : 2 ≤ m) (a : Fin m → ℂ)
    (hUnit : ∀ i, ‖a i‖ ≤ 1) (cap : ℝ) (s : MachineState)
    (h : GeometricOutcome m B 1 (m-1) (fun i => ‖a i-rootMean a‖) cap s)
    (hThin : s.indices 3=0) :
    ‖rootMean a+((2*s.registers 1:ℝ):ℂ)‖ ≤ 9 ∧
      ‖rootMean a+Complex.I*((2*s.registers 1:ℝ):ℂ)‖ ≤ 9 := by
  obtain ⟨hPos,hOrder,_,_⟩:=thin_all_roots m B hm _ cap s h hThin
  have hr : 0 ≤ s.registers 1:=hPos.le.trans hOrder
  have hUpper:=thin_upper_le_four_at_mean hm a hUnit cap s h hThin
  have hMean:=mean_norm_le_one a (by omega : 0 < m) hUnit
  have hOffset : ‖((2*s.registers 1:ℝ):ℂ)‖=2*s.registers 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hImag : ‖Complex.I*((2*s.registers 1:ℝ):ℂ)‖=2*s.registers 1 := by
    rw [norm_mul,Complex.norm_I,one_mul,hOffset]
  constructor
  · calc
      _ ≤ ‖rootMean a‖+‖((2*s.registers 1:ℝ):ℂ)‖:=norm_add_le _ _
      _ ≤ 9:=by rw [hOffset];linarith
  · calc
      _ ≤ ‖rootMean a‖+‖Complex.I*((2*s.registers 1:ℝ):ℂ)‖:=norm_add_le _ _
      _ ≤ 9:=by rw [hImag];linarith

theorem three_thin_queries_impossible {m B : ℕ} (hm : 2 ≤ m)
    (p : ℂ[X]) (a b c : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i)))
    (hc : p=∏ i, (X-C (c i))) (cap0 cap1 cap2 : ℝ)
    (s0 s1 s2 : MachineState)
    (h0 : GeometricOutcome m B 1 (m-1) (fun i => ‖a i-rootMean a‖) cap0 s0)
    (h1 : GeometricOutcome m B 1 (m-1)
      (fun i => ‖b i-(rootMean a+((2*s0.registers 1:ℝ):ℂ))‖) cap1 s1)
    (h2 : GeometricOutcome m B 1 (m-1)
      (fun i => ‖c i-(rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖) cap2 s2)
    (ht0 : s0.indices 3=0) (ht1 : s1.indices 3=0) (ht2 : s2.indices 3=0) : False := by
  obtain ⟨hL0,hOrder,hW0,hA⟩:=thin_all_roots m B hm _ cap0 s0 h0 ht0
  obtain ⟨hL1,_,hW1,hB⟩:=thin_all_roots m B hm _ cap1 s1 h1 ht1
  obtain ⟨hL2,_,hW2,hC⟩:=thin_all_roots m B hm _ cap2 s2 h2 ht2
  have hB' : ∀ i, s1.registers 0 ≤ ‖a i-(rootMean a+((2*s0.registers 1:ℝ):ℂ))‖ ∧
      ‖a i-(rootMean a+((2*s0.registers 1:ℝ):ℂ))‖ ≤ s1.registers 1 :=
    (forall_root_predicate_iff p a b ha hb (fun z =>
      s1.registers 0 ≤ ‖z-(rootMean a+((2*s0.registers 1:ℝ):ℂ))‖ ∧
      ‖z-(rootMean a+((2*s0.registers 1:ℝ):ℂ))‖ ≤ s1.registers 1)).mpr hB
  have hC' : ∀ i, s2.registers 0 ≤ ‖a i-(rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖ ∧
      ‖a i-(rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖ ≤ s2.registers 1 :=
    (forall_root_predicate_iff p a c ha hc (fun z =>
      s2.registers 0 ≤ ‖z-(rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖ ∧
      ‖z-(rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ))‖ ≤ s2.registers 1)).mpr hC
  exact three_shells_at_mean_impossible a (by omega) (s0.registers 1) (1/(2:ℝ)^18)
    (s0.registers 0) (s1.registers 0) (s1.registers 1) (s2.registers 0) (s2.registers 1)
    (hL0.trans_le hOrder) (by positivity) (by norm_num) hL0.le hL1.le hL2.le
    hW0 hW1 hW2 hA hB' hC'

end NLASmallAnnulusShell
end
