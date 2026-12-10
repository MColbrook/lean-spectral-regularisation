module

/- Exact source target counts: g=1 for2<=m<=200, and ceil(m/50) above200.
   These are mathematical specifications. Charged index code computes them. -/
public import SpectralRegularisation.Implementation.RootSplitNumericsWork

@[expose] public section

namespace NLAAnnulusTargetCounts
open NLARootSplitNumerics

def targetLower (m : ℕ) : ℕ := if m ≤ 200 then 1 else lowerCount m
def targetUpper (m : ℕ) : ℕ := m-targetLower m

theorem small_targets (m : ℕ) (hm : m ≤ 200) :
    targetLower m=1 ∧ targetUpper m=m-1 := by
  simp [targetLower,targetUpper,hm]

theorem large_targets (m : ℕ) (hm : 200 < m) :
    targetLower m=lowerCount m ∧ targetUpper m=upperCount m := by
  simp [targetLower,targetUpper,upperCount,show ¬ m ≤ 200 by omega]

theorem targets_balanced (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ targetLower m ∧ targetLower m ≤ targetUpper m ∧ targetUpper m < m ∧
      targetLower m+targetUpper m=m := by
  by_cases hSmall : m ≤ 200
  · obtain ⟨hG,hH⟩ := small_targets m hSmall
    rw [hG,hH]
    omega
  · obtain ⟨hG,hH⟩ := large_targets m (by omega)
    rw [hG,hH]
    exact balanced_counts m (by omega)

theorem small_shell_mass (m : ℕ) (hm : 2 ≤ m) (hSmall : m ≤ 200) :
    targetUpper m-targetLower m+2=m := by
  obtain ⟨hG,hH⟩ := small_targets m hSmall
  rw [hG,hH]
  omega

theorem large_split_bounds (m k : ℕ) (hm : 200 < m)
    (hgk : targetLower m ≤ k) (hkh : k ≤ targetUpper m) :
    m ≤ 50*k ∧ m ≤ 50*(m-k) ∧ 50*k ≤ 49*m ∧ 50*(m-k) ≤ 49*m := by
  obtain ⟨hG,hH⟩ := large_targets m hm
  rw [hG] at hgk
  rw [hH] at hkh
  unfold lowerCount at hgk
  unfold upperCount lowerCount at hkh
  omega

theorem large_cluster_remainder (m k : ℕ) (hm : 200 < m) (hkm : k ≤ m)
    (hhk : targetUpper m < k) : 50*(m-k) < m := by
  rw [(large_targets m hm).2] at hhk
  unfold upperCount lowerCount at hhk
  omega

theorem large_common_shell_mass (m : ℕ) (hm : 200 < m) :
    22*m ≤ 25*(m-6*targetLower m+6) ∧ derivativeOrder m < m-6*targetLower m+6 := by
  rw [(large_targets m hm).1]
  exact common_shell_mass m hm

end NLAAnnulusTargetCounts
