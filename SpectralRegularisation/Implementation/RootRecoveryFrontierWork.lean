module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorFrontierWork
public import SpectralRegularisation.Implementation.RootRecoverySplitFreshnessWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorFreshnessWork
public import SpectralRegularisation.Implementation.RootRecoveryOccurrenceGeometryWork

@[expose] public section

/-! SAME-code freshness strengthening of the frozen Split2. Original proof
composition is attributed reuse with zero repeated credit; new conclusions
retain actual recovery input arena <= inner source <= returned frontier.
Checked query interpretation discharges every local factor-domain promise.
The executed program is the SAME fixed radix-four/power-two recovery code.
Occurrences are proof-only and retain multiplicity; there is no runtime sort,
partition table, inverse, supplied factor, future trace or clock certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecoveryFrontier
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecoveryEntry NLARootRecoveryOccurrenceGeometry NLARootQuerySplit
  NLARootPrecisionProgram NLARootRadiusEndpoints NLAAnnulusQueryNumerics
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABalancedRecoveryUniformClock NLABalancedRecoveryUniformExecution
  NLABrentKungTraceFunctional
open scoped BigOperators

theorem recover_from_split_geometry_bounded (m bits k source arena g h tag : ℕ)
    (hm : 2 ≤ m) (hg : 0<g) (hh : h<m)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (roots : Fin m→ℂ) (hFactor : p=∏ i,(X-C (roots i)))
    (hUnit : ∀ i,‖roots i‖ ≤ 1) (c : ℂ) (hc : ‖c‖ ≤ 13) (r : ℝ)
    (hGeometry : SplitGeometry m (precisionB m bits) g h (fun i=>‖roots i-c‖)
      (max (1+‖c‖) (4*threshold (precisionB m bits))) r k tag)
    (hSeparate : source+2*(m+1) ≤ arena)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=source) (hArena : s.indices 32003=arena)
    (hOriginal : s.indices 33302=source) (hTag : s.indices 32011=tag)
    (hC : centre s=c) (hR : radius s=r)
    (hWords : ∀ i<m+1,readComplex s.memory source i=p.coeff i) :
    ∃ ticks final q,execute recoveryProgram ticks s=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧ Output m k bits tag source arena p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧
      0<k ∧ k ≤ m ∧ (tag=1 → k<m) ∧ (tag=2 → q=(X-C c)^k) ∧ arena ≤ final.indices 16 ∧ arena ≤ final.indices 18 ∧ final.indices 18 ≤ NLABalancedRecoveryFrontierLayout.factorEnd 4 m k arena := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hFo,hGo,hPositive,hCount,hProper,hCluster,hLower,hFront⟩:=
    NLARootRecoverySplitFreshness.recover_from_split_geometry_fresh m bits k source arena g h tag hm hg hh
      p hp hDegree roots hFactor hUnit c hc r hGeometry hSeparate s hpc hM hK hBits hSource hArena hOriginal hTag hC hR hWords
  have hUpper : u.indices 18 ≤ NLABalancedRecoveryFrontierLayout.factorEnd 4 m k arena := by
    rcases geometry_cases hm hg hh p roots hFactor hUnit c hc r hGeometry with ⟨rfl,D⟩|⟨rfl,D⟩
    · have hN : NLARootCircleNormalizationMath.normalizedCircle m c r p=
          rootPolynomial (normalizedRoots roots c r) := by
        simpa only [rootPolynomial] using D.normalized_factor
      have hF : p=rootPolynomial (fun i=>c+(r:ℂ)*normalizedRoots roots c r i) := by
        simpa only [rootPolynomial] using D.original_factor
      obtain ⟨T,v,qv,hVRun,hVHalt,hVClock,Ov,hVFo,hVGo,hBound⟩:=
        NLABalancedRecoveryFactorFrontier.recoveryProgram_circle_bounded 4 2 m bits k source arena
          (by decide) (by decide) rfl hm D.proper_count p hp hDegree
          c r (separationFraction m) D.centre_bound D.positive_radius D.radius_bound
          D.positive_sigma D.scaled_sigma D.all_roots_gap (normalizedRoots roots c r) hN hF
          D.inside D.outside D.original_unit hSeparate s hpc hM hK hBits hSource hArena hOriginal hTag hC hR hWords
      have same := (execute_halted_trace_unique _ _ _ _ _ _ hRun hVRun hHalt hVHalt).2
      rw [same];exact hBound
    · let a : Fin k→ℂ := fun i=>roots (Fin.castLE D.count_bound i)
      let tail : Fin (m-k)→ℂ := fun j=>roots ⟨k+j.val,by have h:=j.isLt;omega⟩
      have hF : p=rootPolynomial a*rootPolynomial tail := by
        simpa only [rootPolynomial,a,tail] using D.factor
      obtain ⟨T,v,hVRun,hVHalt,hVClock,Ov,hVFo,hVGo,hBound⟩:=
        NLABalancedRecoveryFactorFrontier.recoveryProgram_cluster_bounded 4 2 m bits k source arena
          (by decide) D.count_bound p hp hDegree a tail hF D.inside_unit D.outside_unit
          c D.centre_bound D.close hSeparate s hpc hM hK hBits hSource hArena hOriginal hTag hC hWords
      have same := (execute_halted_trace_unique _ _ _ _ _ _ hRun hVRun hHalt hVHalt).2
      rw [same];exact hBound
  exact ⟨t,u,q,hRun,hHalt,hClock,O,hFo,hGo,hPositive,hCount,hProper,hCluster,hLower,hFront,hUpper⟩

theorem recover_from_small_output_bounded {queryRadix m bits k source arena tag : ℕ}
    {p : ℂ[X]} {roots : Fin m→ℂ} {c : ℂ} {r : ℝ} {initial s : MachineState}
    (hm : 2 ≤ m) (hp : p.Monic) (hDegree : p.natDegree=m)
    (O : SmallOutput queryRadix m bits source arena p roots c r k tag initial s) :
    ∃ ticks final q,execute recoveryProgram ticks {s with pc:=0}=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧ Output m k bits tag source (s.indices 32003) p q c {s with pc:=0} final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧
      0<k ∧ k ≤ m ∧ (tag=1 → k<m) ∧ (tag=2 → q=(X-C c)^k) ∧ s.indices 32003 ≤ final.indices 16 ∧ s.indices 32003 ≤ final.indices 18 ∧ final.indices 18 ≤ NLABalancedRecoveryFrontierLayout.factorEnd 4 m k (s.indices 32003) := by
  exact recover_from_split_geometry_bounded m bits k source (s.indices 32003) 1 (m-1) tag hm (by decide) (by omega)
    p hp hDegree roots O.factor O.unit c (O.centre_bound.trans (by norm_num)) r O.geometry O.fresh
    {s with pc:=0} rfl O.degree_arg O.inner_degree O.bits_arg O.source_arg rfl
    O.cache.2.2.1 O.tag_arg O.centre_arg O.radius_arg O.words

end NLARootRecoveryFrontier
end
