module

public import SpectralRegularisation.Implementation.RootRecursionMassWork

@[expose] public section

/-! Ghost recurrence weights also charge the actual degree-zero child call.
The cluster branch still executes its outer base case when k=m. These bounds
therefore use max(1,degree), rather than silently giving that call zero cost.
No whole-program execution or runtime bound is asserted in this module. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionPositiveMass
open NLARootRecursionMass NLARootRecursionContraction NLARootSplitNumerics
  NLAAnnulusTargetCounts

def weight (m : ℕ) : ℝ := ((max 1 m : ℕ):ℝ)^(19/10:ℝ)

def smallCount (m : ℕ) : ℕ := if m=0 then 1 else 3*m-1

theorem weight_nonneg (m : ℕ) : 0≤weight m := by
  exact Real.rpow_nonneg (by positivity) _

theorem max_le_weight (m : ℕ) : ((max 1 m : ℕ):ℝ)≤weight m := by
  have hx : (1:ℝ)≤((max 1 m : ℕ):ℝ) := by exact_mod_cast (Nat.le_max_left 1 m)
  have h:=Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)≤19/10)
  simpa only [Real.rpow_one,weight] using h

theorem small_count_bound (m : ℕ) : (smallCount m:ℝ)≤3*weight m := by
  have hn : smallCount m≤3*max 1 m := by unfold smallCount;split_ifs <;> omega
  have hr : (smallCount m:ℝ)≤3*((max 1 m : ℕ):ℝ) := by exact_mod_cast hn
  have hw:=max_le_weight m
  linarith

theorem small_circle_count (m k : ℕ) (hk : 0<k) (hkm : k<m) :
    smallCount k+smallCount (m-k)+1≤smallCount m := by
  have h0 : k≠0 := by omega
  have h1 : m-k≠0 := by omega
  have h2 : m≠0 := by omega
  simpa only [smallCount,if_neg h0,if_neg h1,if_neg h2] using small_circle_node_count m k hk hkm

theorem small_cluster_count (m k : ℕ) (hm : 2≤m) (hk : 0<k) (hkm : k≤m) :
    smallCount (m-k)+1≤smallCount m := by
  have h0 : m≠0 := by omega
  simpa only [smallCount,if_neg h0] using small_cluster_node_count m k hm hk hkm

theorem large_circle_children (m k : ℕ) (hm : 200<m)
    (hg : targetLower m≤k) (hh : k≤targetUpper m) :
    weight (derivativeDegree m)+weight k+weight (m-k)<(993/1000:ℝ)*weight m := by
  have hT:=targets_balanced m (by omega)
  have hd : 1≤derivativeDegree m := by have h:=derivative_degree_bounds m hm;omega
  have hk : 1≤k := by omega
  have ho : 1≤m-k := by omega
  have hM : 1≤m := by omega
  simpa only [weight,Nat.max_eq_right hd,Nat.max_eq_right hk,Nat.max_eq_right ho,
    Nat.max_eq_right hM] using large_circle_mass m k hm hg hh

theorem large_cluster_children (m k : ℕ) (hm : 200<m) (hk : k≤m)
    (hCluster : targetUpper m<k) :
    weight (derivativeDegree m)+weight (m-k)<(3/100:ℝ)*weight m := by
  have hd : 1≤derivativeDegree m := by have h:=derivative_degree_bounds m hm;omega
  have hM : 1≤m := by omega
  have hOuter:=large_cluster_remainder m k hm hk hCluster
  have hOuterNat : 50*max 1 (m-k)≤m := by
    rcases le_total 1 (m-k) with h|h
    · rw [Nat.max_eq_right h];omega
    · rw [Nat.max_eq_left h];omega
  have hOuterR : ((max 1 (m-k):ℕ):ℝ)≤(1/50:ℝ)*(m:ℝ) := by
    have h : 50*((max 1 (m-k):ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast hOuterNat
    linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hPow:=Real.rpow_le_rpow (by positivity : 0≤((max 1 (m-k):ℕ):ℝ)) hOuterR
    (by norm_num : 0≤(19/10:ℝ))
  rw [Real.mul_rpow (by norm_num) hmR.le] at hPow
  have hSmall:=mul_lt_mul_of_pos_right small_child_fraction (Real.rpow_pos_of_pos hmR (19/10:ℝ))
  have hD:=derivative_mass m hm
  have hP : 0<(m:ℝ)^(19/10:ℝ) := Real.rpow_pos_of_pos hmR _
  simp only [weight,Nat.max_eq_right hd,Nat.max_eq_right hM]
  linarith

end NLARootRecursionPositiveMass
end
