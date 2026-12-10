module

public import SpectralRegularisation.Implementation.RootRecursionContractionAcceptedWork
public import SpectralRegularisation.Implementation.RootRecursionSizeWork
public import SpectralRegularisation.Implementation.AnnulusTargetCountsWork

@[expose] public section

/-! Apply the kernel-checked rational-power margins to the exact source
integer child degrees. Circle and cluster cases count the children that the
fixed program actually calls; the cluster case has no inner root recursion.
These are mathematical recurrence ingredients, not a whole time theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionMass
open NLARootRecursionContraction NLARootSplitNumerics NLAAnnulusTargetCounts

theorem derivative_mass (m : ℕ) (hm : 200<m) :
    (derivativeDegree m:ℝ)^(19/10:ℝ) < (29/1000:ℝ)*(m:ℝ)^(19/10:ℝ) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hd:=derivative_degree_bounds m hm
  have hdR : (derivativeDegree m:ℝ) ≤ (31/200:ℝ)*(m:ℝ) := by
    have h : 200*(derivativeDegree m:ℝ)<31*(m:ℝ) := by exact_mod_cast hd.2
    linarith
  have hpow:=Real.rpow_le_rpow (by positivity : 0≤(derivativeDegree m:ℝ)) hdR (by norm_num : 0≤(19/10:ℝ))
  rw [Real.mul_rpow (by norm_num) hmR.le] at hpow
  exact hpow.trans_lt (mul_lt_mul_of_pos_right derivative_fraction (Real.rpow_pos_of_pos hmR _))

theorem large_circle_mass (m k : ℕ) (hm : 200<m)
    (hg : targetLower m ≤ k) (hh : k ≤ targetUpper m) :
    (derivativeDegree m:ℝ)^(19/10:ℝ)+(k:ℝ)^(19/10:ℝ)+
      ((m-k:ℕ):ℝ)^(19/10:ℝ) < (993/1000:ℝ)*(m:ℝ)^(19/10:ℝ) := by
  obtain ⟨hLow,hOther,hHigh,hOtherHigh⟩:=large_split_bounds m k hm hg hh
  have hk : k≤m := by have h:=targets_balanced m (by omega);omega
  have hLowR : (m:ℝ)/50 ≤ k := by
    have h : (m:ℝ) ≤ 50*(k:ℝ) := by exact_mod_cast hLow
    linarith
  have hHighR : (k:ℝ) ≤ 49*(m:ℝ)/50 := by
    have h : 50*(k:ℝ) ≤ 49*(m:ℝ) := by exact_mod_cast hHigh
    linarith
  have hPair:=symmetric_children_nineteen_tenths (m:ℝ) (k:ℝ) (by positivity) hLowR hHighR
  rw [←Nat.cast_sub hk] at hPair
  have hD:=derivative_mass m hm
  have hP : 0<(m:ℝ)^(19/10:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<m by omega)) _
  linarith

theorem large_cluster_mass (m k : ℕ) (hm : 200<m) (hk : k≤m)
    (hCluster : targetUpper m<k) :
    (derivativeDegree m:ℝ)^(19/10:ℝ)+((m-k:ℕ):ℝ)^(19/10:ℝ) <
      (3/100:ℝ)*(m:ℝ)^(19/10:ℝ) := by
  have hOuter:=large_cluster_remainder m k hm hk hCluster
  have hOuterR : ((m-k:ℕ):ℝ) ≤ (1/50:ℝ)*(m:ℝ) := by
    have h : 50*((m-k:ℕ):ℝ)<(m:ℝ) := by exact_mod_cast hOuter
    linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hPow:=Real.rpow_le_rpow (by positivity : 0≤((m-k:ℕ):ℝ)) hOuterR (by norm_num : 0≤(19/10:ℝ))
  rw [Real.mul_rpow (by norm_num) hmR.le] at hPow
  have hSmall:=mul_lt_mul_of_pos_right small_child_fraction (Real.rpow_pos_of_pos hmR (19/10:ℝ))
  have hD:=derivative_mass m hm
  have hP : 0<(m:ℝ)^(19/10:ℝ) := Real.rpow_pos_of_pos hmR _
  linarith

theorem small_circle_node_count (m k : ℕ) (hk : 0<k) (hkm : k<m) :
    (3*k-1)+(3*(m-k)-1)+1 ≤ 3*m-1 := by omega

theorem small_cluster_node_count (m k : ℕ) (hm : 2≤m) (hk : 0<k) (hkm : k≤m) :
    (if m-k=0 then 1 else 3*(m-k)-1)+1 ≤ 3*m-1 := by
  split_ifs <;> omega

theorem absorb_large_step (D C mass childMass : ℝ) (hD : 0≤D) (hC : 1000*D≤C)
    (hMass : 0≤mass) (hChildren : childMass≤(993/1000:ℝ)*mass) :
    D*mass+C*childMass ≤ C*mass := by
  have hC0 : 0≤C := by linarith
  have hScale:=mul_le_mul_of_nonneg_left hChildren hC0
  have hCoeff : D+(993/1000:ℝ)*C≤C := by linarith
  have hBound:=mul_le_mul_of_nonneg_right hCoeff hMass
  nlinarith only [hScale,hBound]

end NLARootRecursionMass
end
