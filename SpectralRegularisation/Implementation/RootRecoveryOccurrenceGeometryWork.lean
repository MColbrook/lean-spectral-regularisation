module

public import SpectralRegularisation.Implementation.RootQuerySplitWork
public import SpectralRegularisation.Implementation.RootRecoveryEntryWork
public import SpectralRegularisation.Implementation.FiniteRootProductSplitWork

@[expose] public section

/-! Pure occurrence geometry derived from the SAME roots/count returned by an
actual query entry. No sorted-root input, new partition, root array or runtime
reordering is supplied. The generic unordered reindex bridge is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecoveryOccurrenceGeometry
open Polynomial NLARootQuerySplit NLARootRecoveryEntry NLARootCircleNormalizationMath
  NLARootPrecisionProgram NLAAnnulusQueryNumerics NLARootRadiusEndpoints
open scoped BigOperators

structure CircleData (m k b : ℕ) (p : ℂ[X]) (roots : Fin m→ℂ) (c : ℂ) (r : ℝ) : Prop where
  positive_count : 0<k
  proper_count : k<m
  positive_radius : 0<r
  radius_bound : r ≤ 16
  centre_bound : ‖c‖ ≤ 16
  positive_sigma : 0<separationFraction m
  scaled_sigma : 1 ≤ (2:ℝ)^22*m*separationFraction m
  normalized_factor : normalizedCircle m c r p=∏ i,(X-C (normalizedRoots roots c r i))
  original_factor : p=∏ i,(X-C (c+(r:ℂ)*normalizedRoots roots c r i))
  inside : ∀ i:Fin m,i.val<k → ‖normalizedRoots roots c r i‖ ≤ 1-separationFraction m
  outside : ∀ i:Fin m,k ≤ i.val → 1+separationFraction m ≤ ‖normalizedRoots roots c r i‖
  original_unit : ∀ i,‖c+(r:ℂ)*normalizedRoots roots c r i‖ ≤ 1
  all_roots_gap : ∀ z,(normalizedCircle m c r p).IsRoot z →
    ‖z‖ ≤ 1-separationFraction m ∨ 1+separationFraction m ≤ ‖z‖

structure ClusterData (m k b : ℕ) (p : ℂ[X]) (roots : Fin m→ℂ) (c : ℂ) : Prop where
  positive_count : 0<k
  count_bound : k ≤ m
  centre_bound : ‖c‖ ≤ 2
  factor : p=(∏ i:Fin k,(X-C (roots (Fin.castLE count_bound i))))*
    ∏ j:Fin (m-k),(X-C (roots ⟨k+j.val,by omega⟩))
  inside_unit : ∀ i:Fin k,‖roots (Fin.castLE count_bound i)‖ ≤ 1
  outside_unit : ∀ j:Fin (m-k),‖roots ⟨k+j.val,by omega⟩‖ ≤ 1
  close : ∀ i:Fin k,‖roots (Fin.castLE count_bound i)-c‖ ≤ (1/2:ℝ)^(b+20*m+20)/2

theorem normalizedRoots_back {m : ℕ} (roots : Fin m→ℂ) (c : ℂ) (r : ℝ) (hr : r≠0) (i : Fin m) :
    c+(r:ℂ)*normalizedRoots roots c r i=roots i := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr
  dsimp [normalizedRoots]
  field_simp [hrC]
  <;> ring

theorem circle_from_geometry {m k b g h tag : ℕ} (hm : 2 ≤ m) (hg : 0<g) (hh : h<m)
    (p : ℂ[X]) (roots : Fin m→ℂ) (hFactor : p=∏ i,(X-C (roots i)))
    (hUnit : ∀ i,‖roots i‖ ≤ 1) (c : ℂ) (hc : ‖c‖ ≤ 13) (r : ℝ)
    (hGeometry : SplitGeometry m (precisionB m b) g h (fun i=>‖roots i-c‖)
      (max (1+‖c‖) (4*threshold (precisionB m b))) r k tag) (hTag : tag=1) :
    CircleData m k b p roots c r := by
  rcases hGeometry with ⟨hgk,hkh,ht,hr,hCap,hIn,hOut,hIff,hEquiv⟩|⟨hhk,hkm,ht,hr,hSmall,hIff,hEquiv,hMany⟩
  · obtain ⟨hr16,hsigma,hsigma1,hScaled,hInNorm,hOutNorm,hNormEquiv⟩:=
      circle_recovery_promises hm roots c r hr hc hCap hIn hOut hEquiv
    refine ⟨by omega,by omega,hr,hr16,by linarith,hsigma,hScaled,?_,?_,hInNorm,hOutNorm,?_,?_⟩
    · rw [hFactor];exact normalizedCircle_rootProduct roots c r (ne_of_gt hr)
    · simpa only [normalizedRoots_back roots c r (ne_of_gt hr)] using hFactor
    · intro i;rw [normalizedRoots_back roots c r (ne_of_gt hr)];exact hUnit i
    · exact circle_all_roots_gap roots p hFactor c r hr hIn hOut
  · omega

theorem cluster_from_geometry {m k b g h tag : ℕ}
    (p : ℂ[X]) (roots : Fin m→ℂ) (hFactor : p=∏ i,(X-C (roots i)))
    (hUnit : ∀ i,‖roots i‖ ≤ 1) (c : ℂ) (r : ℝ)
    (hGeometry : SplitGeometry m (precisionB m b) g h (fun i=>‖roots i-c‖)
      (max (1+‖c‖) (4*threshold (precisionB m b))) r k tag) (hTag : tag=2) :
    ClusterData m k b p roots c := by
  rcases hGeometry with ⟨hgk,hkh,ht,hr,hCap,hIn,hOut,hIff,hEquiv⟩|⟨hhk,hkm,ht,hr,hSmall,hIff,hEquiv,hMany⟩
  · omega
  · have hk : 0<k := by omega
    have hInside : ∀ i:Fin m,i.val<k → ‖roots i-c‖ < r := by
      intro i hi;exact (hIff i).mpr hi
    obtain ⟨hc,hClose⟩:=cluster_recovery_promises hk hkm roots hUnit c r hSmall hInside
    refine ⟨hk,hkm,le_of_lt hc,?_,?_,?_,?_⟩
    · exact hFactor.trans (NLAFiniteRootProductSplit.root_product_prefix_tail m k hkm roots)
    · intro i;exact hUnit _
    · intro i;exact hUnit _
    · intro i;exact hClose _ i.isLt

theorem geometry_cases {m k b g h tag : ℕ} (hm : 2 ≤ m) (hg : 0<g) (hh : h<m)
    (p : ℂ[X]) (roots : Fin m→ℂ) (hFactor : p=∏ i,(X-C (roots i)))
    (hUnit : ∀ i,‖roots i‖ ≤ 1) (c : ℂ) (hc : ‖c‖ ≤ 13) (r : ℝ)
    (hGeometry : SplitGeometry m (precisionB m b) g h (fun i=>‖roots i-c‖)
      (max (1+‖c‖) (4*threshold (precisionB m b))) r k tag) :
    (tag=1 ∧ CircleData m k b p roots c r) ∨ (tag=2 ∧ ClusterData m k b p roots c) := by
  rcases hGeometry with hCircle|hCluster
  · have ht : tag=1 := hCircle.2.2.1
    exact Or.inl ⟨ht,circle_from_geometry hm hg hh p roots hFactor hUnit c hc r (Or.inl hCircle) ht⟩
  · have ht : tag=2 := hCluster.2.2.1
    exact Or.inr ⟨ht,cluster_from_geometry (g:=g) p roots hFactor hUnit c r (Or.inr hCluster) ht⟩

theorem small_output_geometry {radix m k b source arena tag : ℕ} {p : ℂ[X]} {roots : Fin m→ℂ}
    {c : ℂ} {r : ℝ} {initial final : DeterministicSpectralRegularisation.MachineState}
    (hm : 2 ≤ m) (O : SmallOutput radix m b source arena p roots c r k tag initial final) :
    (tag=1 ∧ CircleData m k b p roots c r) ∨ (tag=2 ∧ ClusterData m k b p roots c) := by
  exact geometry_cases hm (by decide) (by omega) p roots O.factor O.unit c
    (O.centre_bound.trans (by norm_num)) r O.geometry

end NLARootRecoveryOccurrenceGeometry
end
