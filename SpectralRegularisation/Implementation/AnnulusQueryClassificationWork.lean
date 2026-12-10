module

/- Pure interpretation of the already executed near-zero query. Its computed
   count either supplies a circle/cluster or discharges the shell-start promise.
   No execution claim for the later three-outcome controller is made here. -/
public import SpectralRegularisation.Implementation.AnnulusMidpointExecutionWork
public import SpectralRegularisation.Implementation.AnnulusGapShellClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusQueryClassification
open DeterministicSpectralRegularisation NLARootRadiusEndpointContract
  NLARootRadiusEndpoints NLAAnnulusInterval NLAAnnulusQueryNumerics

theorem unit_disk_radius_cap (m : ℕ) (roots : Fin m → ℂ)
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (c : ℂ) :
    ∀ i, ‖roots i-c‖ ≤ 1+‖c‖ := by
  intro i
  exact (norm_sub_le (roots i) c).trans (add_le_add (hRoots i) le_rfl)

theorem endpoint_lower_cap (m B : ℕ) (roots : Fin m → ℂ) (c : ℂ)
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (L U : Fin m → ℝ)
    (hSpec : ∀ i, EndpointSpec m B ‖roots i-c‖ (L i) (U i)) :
    ∀ i, L i ≤ 1+‖c‖ := by
  intro i
  exact (hSpec i).1.trans (unit_disk_radius_cap m roots hRoots c i)

theorem query_margins_and_cluster (m B k j : ℕ) (hm : 2 ≤ m) (hjk : j ≤ k) (hkm : k ≤ m)
    (r L U : Fin m → ℝ) (hSpec : ∀ i, EndpointSpec m B (r i) (L i) (U i))
    (hLower : ∀ i : Fin m, i.val < k → U i < inner m j (threshold B))
    (hUpper : ∀ i : Fin m, k ≤ i.val → outer m j (threshold B) < L i) :
    0 < NLAAnnulusScanClient.midpoint m j (threshold B) ∧
    NLAAnnulusScanClient.midpoint m j (threshold B) < 4*threshold B ∧
    (∀ i : Fin m, i.val < k → r i ≤
      (1-separationFraction m)*NLAAnnulusScanClient.midpoint m j (threshold B)) ∧
    (∀ i : Fin m, k ≤ i.val →
      (1+separationFraction m)*NLAAnnulusScanClient.midpoint m j (threshold B) ≤ r i) ∧
    (∀ i : Fin m, i.val < k → r i < 4*threshold B) := by
  have he : 0 < threshold B := by unfold threshold;positivity
  have hBounds := midpoint_positive_and_lt_four m j hm (hjk.trans hkm) (threshold B) he
  have hMargins := midpoint_margin_identities m j hm (threshold B)
  refine ⟨hBounds.1,hBounds.2,?_,?_,?_⟩
  · intro i hi
    rw [hMargins.1]
    exact ((hSpec i).2.1.trans_lt (hLower i hi)).le
  · intro i hi
    rw [hMargins.2]
    exact ((hUpper i hi).trans_le (hSpec i).1).le
  · intro i hi
    exact ((hSpec i).2.1.trans_lt (hLower i hi)).trans
      ((NLAAnnulusScanClient.radii_strict hm he).1.trans hBounds.2)

theorem query_cluster_embedding (m B k : ℕ) (hkm : k ≤ m) (r : Fin m → ℝ)
    (hSmall : ∀ i : Fin m, i.val < k → r i < 4*threshold B) :
    ∃ f : Fin k → Fin m, Function.Injective f ∧ ∀ i, r (f i) < 4*threshold B := by
  let f : Fin k → Fin m := fun i => ⟨i.val,i.isLt.trans_le hkm⟩
  refine ⟨f,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin m => x.val) hij
  · intro i
    exact hSmall (f i) i.isLt

theorem query_count_forces_positive_start (m B g k left right : ℕ)
    (hg : 1 ≤ g) (hgm : g ≤ m) (hkg : k < g) (r : Fin m → ℝ) (memory : ℕ → ℝ)
    (hSpec : ∀ i, EndpointSpec m B (r i) (memory (left+i.val)) (memory (right+i.val)))
    (hMono : Monotone (fun i : Fin m => memory (left+i.val)))
    (hZero : ∀ cut ≤ m, (∀ i : Fin m, i.val < cut → memory (left+i.val)=0) → cut ≤ k) :
    0 < memory (left+(g-1)) := by
  exact NLAAnnulusGapShellClient.positive_start_from_query_count m g k hg hgm
    (fun i : Fin m => memory (left+i.val))
    (fun i => (NLAAnnulusShellContract.endpoint_nonnegative_positive m B _ _ _ (hSpec i)).1)
    hMono hZero hkg

end NLAAnnulusQueryClassification
end
