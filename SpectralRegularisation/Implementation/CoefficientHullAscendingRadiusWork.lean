module

/- Bind the computed coefficient hull's actual index intervals to ordered
   root radii. Reuses the earlier Mahler/tropical comparison and exact
   numerical multiplier proofs; no logarithm or root opcode is introduced.
   Finite roots and exp values are ghost mathematical interpretations only. -/
public import SpectralRegularisation.Implementation.HullBreakIndexWork
public import SpectralRegularisation.Implementation.CoefficientRootRadiusWork

@[expose] public section

noncomputable section
namespace NLACoefficientHullAscendingRadius
open Polynomial NLAMahlerTropicalBand NLATropicalRadiusComparison
open NLATropicalRootCertificate NLACoefficientHull NLARootRadiusNumerics
open NLACoefficientRootRadius NLAHullBreakIndex NLAUpperHullGeometry NLAUpperHullHinge
open scoped BigOperators

theorem computed_powered_ascending_certificate {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (N : ℕ) (hN : 0 < N)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) :
    ∃ a : ℝ, ∃ x : Fin n → ℝ, Monotone x ∧
      List.ofFn x = breaksAscending (coefficientHull (rootProduct c (fun j => z j^N))) ∧
      (∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j^N)) t = a+hingeValue x t) ∧
      ∀ j, |x j/(N : ℝ)-Real.log ‖z j‖| ≤ hullWidth n/(N : ℝ) := by
  have hCert := coefficientHull_ascending_certificate (rootProduct c (fun j => z j^N))
    (rootProduct_constant_ne_zero c hc _ (fun j => pow_ne_zero N (hz j)))
  rw [rootProduct_natDegree c hc (fun j => z j^N)] at hCert
  obtain ⟨a,x,hx,hList,hHull⟩ := hCert
  exact ⟨a,x,hx,hList,hHull,powered_hull_log_error c hc z hz N hN x hx hRootOrder a hHull⟩

theorem computed_ascending_relative_radii {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) :
    ∃ a : ℝ, ∃ x : Fin n → ℝ, Monotone x ∧
      List.ofFn x = breaksAscending (coefficientHull (rootProduct c (fun j => z j^N))) ∧
      (∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j^N)) t = a+hingeValue x t) ∧
      Monotone (fun j => Real.exp (x j/(N : ℝ))) ∧
      ∀ j, Real.exp (x j/(N : ℝ))/(1+relativeRadiusError m) ≤ ‖z j‖ ∧
        ‖z j‖ ≤ Real.exp (x j/(N : ℝ))*(1+relativeRadiusError m) := by
  have hNat : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hPos : (0 : ℝ) < N := by exact_mod_cast hNat
  obtain ⟨a,x,hx,hList,hHull,_hError⟩ :=
    computed_powered_ascending_certificate c hc z hz N hNat hRootOrder
  have hMultiplier := hull_radius_multiplier hnm hm hN
  refine ⟨a,x,hx,hList,hHull,?_,?_⟩
  · intro i j hij
    exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hPos).mpr (hx hij))
  · intro j
    have h := powered_hull_relative_enclosure c hc z hz N hNat x hx hRootOrder a hHull j
    change Real.exp (x j/(N : ℝ))/Real.exp (hullWidth n/(N : ℝ)) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (x j/(N : ℝ))*Real.exp (hullWidth n/(N : ℝ)) at h
    constructor
    · exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hMultiplier.le).trans h.1
    · exact h.2.trans (mul_le_mul_of_nonneg_left hMultiplier.le (Real.exp_pos _).le)

/-- An actual top hull edge supplies the estimate for every index in its
    full width block; no root-to-edge matching is an input premise. -/
theorem computed_top_edge_relative {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖))
    (b a : Vertex) (rest : List Vertex)
    (hHead : coefficientHull (rootProduct c (fun j => z j^N)) = b::a::rest)
    (j : Fin n) (ha : a.1 ≤ j.val) (hb : j.val < b.1) :
    Real.exp (edgeBreak a b/(N : ℝ))/(1+relativeRadiusError m) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (edgeBreak a b/(N : ℝ))*(1+relativeRadiusError m) := by
  obtain ⟨v,x,_hx,hList,_hHull,_hMono,hBounds⟩ :=
    computed_ascending_relative_radii hnm hm hN c hc z hz hRootOrder
  have hOrder : (b::a::rest).Pairwise (fun b a => a.1 < b.1) := by
    simpa only [hHead] using (coefficientHull_good (rootProduct c (fun j => z j^N))).1
  have hZero : zeroBased (b::a::rest) := by
    simpa only [hHead] using (coefficientHull_good (rootProduct c (fun j => z j^N))).2.2
  have hRead : (List.ofFn x)[j.val]? = some (x j) := by simp
  rw [hList,hHead] at hRead
  have hLookup := top_block_lookup b a rest hOrder hZero j.val ha hb
  have hx : x j = edgeBreak a b := Option.some.inj (hRead.symm.trans hLookup)
  simpa only [hx] using hBounds j

end NLACoefficientHullAscendingRadius
end
