module

public import SpectralRegularisation.Implementation.RootRecursionPositiveMassWork

@[expose] public section

/-! A proof-local certificate for charged root-recursion trees. Constructor
overheads must later be derived from the actual fixed program, with ONE D
valid along the tree. This file alone is not a machine-runtime theorem.
The outer degree-zero cluster call has a real base certificate and positive
weight. Reused exact degree/mass lemmas are attributed to the checked modules.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionTreeBound
open NLARootRecursionPositiveMass NLARootRecursionMass NLARootSplitNumerics
  NLAAnnulusTargetCounts

inductive TraceTree (D : ℝ) : ℕ → ℕ → Prop where
  | base (m ticks : ℕ) (hm : m≤1) (clock : (ticks:ℝ)≤D) : TraceTree D m ticks
  | smallCircle (m k overhead inner outer : ℕ)
      (hm : 2≤m) (hSmall : m≤200) (hk : 0<k) (hkm : k<m)
      (clock : (overhead:ℝ)≤D) (left : TraceTree D k inner) (right : TraceTree D (m-k) outer) :
      TraceTree D m (overhead+inner+outer)
  | smallCluster (m k overhead outer : ℕ)
      (hm : 2≤m) (hSmall : m≤200) (hk : 0<k) (hkm : k≤m)
      (clock : (overhead:ℝ)≤D) (right : TraceTree D (m-k) outer) :
      TraceTree D m (overhead+outer)
  | largeCircle (m k overhead derivative inner outer : ℕ)
      (hm : 200<m) (hg : targetLower m≤k) (hh : k≤targetUpper m)
      (clock : (overhead:ℝ)≤D*weight m)
      (derivativeChild : TraceTree D (derivativeDegree m) derivative)
      (left : TraceTree D k inner) (right : TraceTree D (m-k) outer) :
      TraceTree D m (overhead+derivative+inner+outer)
  | largeCluster (m k overhead derivative outer : ℕ)
      (hm : 200<m) (hk : k≤m) (hCluster : targetUpper m<k)
      (clock : (overhead:ℝ)≤D*weight m)
      (derivativeChild : TraceTree D (derivativeDegree m) derivative)
      (right : TraceTree D (m-k) outer) :
      TraceTree D m (overhead+derivative+outer)

theorem small_count_positive (m : ℕ) : 1≤smallCount m := by
  unfold smallCount
  split_ifs <;> omega

theorem small_bound_to_uniform (D : ℝ) (hD : 0≤D) (m ticks : ℕ)
    (h : (ticks:ℝ)≤D*(smallCount m:ℝ)) : (ticks:ℝ)≤(3000*D)*weight m := by
  have hScale:=mul_le_mul_of_nonneg_left (small_count_bound m) hD
  have hPositive:=mul_nonneg hD (weight_nonneg m)
  nlinarith only [h,hScale,hPositive]

theorem tree_clock_bound (D : ℝ) (hD : 0≤D) (m ticks : ℕ) (tree : TraceTree D m ticks) :
    (m≤200 → (ticks:ℝ)≤D*(smallCount m:ℝ)) ∧ (ticks:ℝ)≤(3000*D)*weight m := by
  induction tree with
  | base m ticks hm hClock =>
    have hCount : (1:ℝ)≤(smallCount m:ℝ) := by exact_mod_cast small_count_positive m
    have hScale:=mul_le_mul_of_nonneg_left hCount hD
    have hs : (ticks:ℝ)≤D*(smallCount m:ℝ) := by nlinarith only [hClock,hScale]
    exact ⟨fun _=>hs,small_bound_to_uniform D hD m ticks hs⟩
  | smallCircle m k overhead inner outer hm hSmall hk hkm hClock left right ihLeft ihRight =>
    have hi:=ihLeft.1 (by omega : k≤200)
    have ho:=ihRight.1 (by omega : m-k≤200)
    have hn : (smallCount k:ℝ)+(smallCount (m-k):ℝ)+1≤(smallCount m:ℝ) :=
      by exact_mod_cast small_circle_count m k hk hkm
    have hScale:=mul_le_mul_of_nonneg_left hn hD
    have hs : ((overhead+inner+outer:ℕ):ℝ)≤D*(smallCount m:ℝ) := by
      push_cast
      nlinarith only [hClock,hi,ho,hScale]
    exact ⟨fun _=>hs,small_bound_to_uniform D hD m _ hs⟩
  | smallCluster m k overhead outer hm hSmall hk hkm hClock right ihRight =>
    have ho:=ihRight.1 (by omega : m-k≤200)
    have hn : (smallCount (m-k):ℝ)+1≤(smallCount m:ℝ) :=
      by exact_mod_cast small_cluster_count m k hm hk hkm
    have hScale:=mul_le_mul_of_nonneg_left hn hD
    have hs : ((overhead+outer:ℕ):ℝ)≤D*(smallCount m:ℝ) := by
      push_cast
      nlinarith only [hClock,ho,hScale]
    exact ⟨fun _=>hs,small_bound_to_uniform D hD m _ hs⟩
  | largeCircle m k overhead derivative inner outer hm hg hh hClock derivativeChild left right ihDerivative ihLeft ihRight =>
    have hMass:=(large_circle_children m k hm hg hh).le
    have hAbsorb:=absorb_large_step D (3000*D) (weight m)
      (weight (derivativeDegree m)+weight k+weight (m-k)) hD (by linarith)
      (weight_nonneg m) hMass
    have ht : ((overhead+derivative+inner+outer:ℕ):ℝ)≤(3000*D)*weight m := by
      push_cast
      nlinarith only [hClock,ihDerivative.2,ihLeft.2,ihRight.2,hAbsorb]
    exact ⟨fun hSmall=>False.elim (by omega),ht⟩
  | largeCluster m k overhead derivative outer hm hk hCluster hClock derivativeChild right ihDerivative ihRight =>
    have hMass0:=large_cluster_children m k hm hk hCluster
    have hMass : weight (derivativeDegree m)+weight (m-k)≤(993/1000:ℝ)*weight m := by
      nlinarith only [hMass0,weight_nonneg m]
    have hAbsorb:=absorb_large_step D (3000*D) (weight m)
      (weight (derivativeDegree m)+weight (m-k)) hD (by linarith) (weight_nonneg m) hMass
    have ht : ((overhead+derivative+outer:ℕ):ℝ)≤(3000*D)*weight m := by
      push_cast
      nlinarith only [hClock,ihDerivative.2,ihRight.2,hAbsorb]
    exact ⟨fun hSmall=>False.elim (by omega),ht⟩

end NLARootRecursionTreeBound
end
