module

public import SpectralRegularisation.Implementation.RootLargeRecoveryFrontierWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFrontierCapWork

@[expose] public section

/-! Actual ordinary split/large paths with a closed additive frontier bound.
Independent pure cap reused with zero credit; execution, strict quality,
frames and rate are retained from SAME-code checked endpoints.
No frontier, future trace or cost certificate is supplied at raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecoveryPolynomialFrontier
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecoveryEntry NLARootRecoveryOccurrenceGeometry NLARootQuerySplit
  NLARootPrecisionProgram NLARootRadiusEndpoints NLAAnnulusQueryNumerics
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABalancedRecoveryUniformClock NLABalancedRecoveryUniformExecution
  NLABrentKungTraceFunctional NLARootRecursiveFrames NLARootLargeRecoveryHandoff
open scoped BigOperators

theorem recover_from_split_geometry (m bits k source arena g h tag : ℕ)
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
    ∃ ticks final q,execute NLABalancedRecoveryUniformClock.recoveryProgram ticks s=some final ∧ Halted NLABalancedRecoveryUniformClock.recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧ NLABalancedRecoveryFactorOutput.Output m k bits tag source arena p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧
      0<k ∧ k ≤ m ∧ (tag=1 → k<m) ∧ (tag=2 → q=(X-C c)^k) ∧ arena ≤ final.indices 16 ∧ arena ≤ final.indices 18 ∧ final.indices 18 ≤ arena+4000000*(m+1)^3 := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hFo,hGo,hPositive,hCount,hProper,hCluster,hLower,hFront,hUpper⟩:=
    NLARootRecoveryFrontier.recover_from_split_geometry_bounded m bits k source arena g h tag hm hg hh
      p hp hDegree roots hFactor hUnit c hc r hGeometry hSeparate s hpc hM hK hBits hSource hArena hOriginal hTag hC hR hWords
  exact ⟨t,u,q,hRun,hHalt,hClock,O,hFo,hGo,hPositive,hCount,hProper,hCluster,hLower,hFront,
    hUpper.trans (NLABalancedRecoveryFrontierCap.factorEnd_bound m k arena hCount)⟩

theorem recover_from_small_output {queryRadix m bits k source arena tag : ℕ}
    {p : ℂ[X]} {roots : Fin m→ℂ} {c : ℂ} {r : ℝ} {initial s : MachineState}
    (hm : 2 ≤ m) (hp : p.Monic) (hDegree : p.natDegree=m)
    (O : SmallOutput queryRadix m bits source arena p roots c r k tag initial s) :
    ∃ ticks final q,execute NLABalancedRecoveryUniformClock.recoveryProgram ticks {s with pc:=0}=some final ∧ Halted NLABalancedRecoveryUniformClock.recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧ NLABalancedRecoveryFactorOutput.Output m k bits tag source (s.indices 32003) p q c {s with pc:=0} final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧
      0<k ∧ k ≤ m ∧ (tag=1 → k<m) ∧ (tag=2 → q=(X-C c)^k) ∧ s.indices 32003 ≤ final.indices 16 ∧ s.indices 32003 ≤ final.indices 18 ∧ final.indices 18 ≤ s.indices 32003+4000000*(m+1)^3 := by
  exact recover_from_split_geometry m bits k source (s.indices 32003) 1 (m-1) tag hm (by decide) (by omega)
    p hp hDegree roots O.factor O.unit c (O.centre_bound.trans (by norm_num)) r O.geometry O.fresh
    {s with pc:=0} rfl O.degree_arg O.inner_degree O.bits_arg O.source_arg rfl
    O.cache.2.2.1 O.tag_arg O.centre_arg O.radius_arg O.words

theorem large_recoveryProgram_correct_with_runs (m bits source parentArena queryArena n top phase : ℕ)
    (hm : 200<m) (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hBefore : source+2*(m+1) ≤ queryArena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hMeta : NLALargeAnnulusOuterInitialization.Metadata m (precisionB m bits) source queryArena n initial)
    (hSuccess : NLALargeAnnulusOuterRound.Success 4 m (precisionB m bits) source queryArena p initial)
    (hCache : ParentCache m bits source parentArena top phase initial)
    (hPrecision : initial.indices 33309=precisionB m bits) :
    ∃ ticks final k tag q c,execute NLARootLargeRecoveryHandoff.recoveryProgram ticks initial=some final ∧ Halted NLARootLargeRecoveryHandoff.recoveryProgram final ∧
      (ticks:ℝ) ≤ recoveryClock m bits ∧
      NLARootLargeRecoveryHandoff.Output m bits source parentArena queryArena top phase k tag p q c initial final ∧
      final.indices 18 ≤ factorArena m bits queryArena+4000000*(m+1)^3 ∧
      ∃ tq u tf v,execute (NLARootQueryRecoveryHandoff.handoffProgram 4) tq {initial with pc:=0}=some u ∧
        Halted (NLARootQueryRecoveryHandoff.handoffProgram 4) u ∧
        execute NLABalancedRecoveryUniformClock.recoveryProgram tf {u with pc:=0}=some v ∧
        Halted NLABalancedRecoveryUniformClock.recoveryProgram v ∧
        ticks=tq+1+tf ∧ tq=3*Nat.clog 2 (precisionB m bits+9)+35 ∧
        (tf:ℝ) ≤ NLABalancedRecoveryUniformClock.bound m bits ∧
        final=relocateState (NLARootQueryRecoveryHandoff.handoffProgram 4).length v ∧
        NLARootLargeRecoveryHandoff.Output m bits source parentArena queryArena top phase k tag p q c initial v ∧
        v.indices 18 ≤ factorArena m bits queryArena+4000000*(m+1)^3 := by
  obtain ⟨t,u,k,tag,q,c,hRun,hHalt,hClock,O,hUpper,hParts⟩:=
    NLARootLargeRecoveryFrontier.recoveryProgram_correct_with_runs m bits source parentArena queryArena n top phase
      hm p hp hDegree hBefore initial hpc hMeta hSuccess hCache hPrecision
  have hCap:=NLABalancedRecoveryFrontierCap.factorEnd_bound m k (factorArena m bits queryArena) O.count_bound
  refine ⟨t,u,k,tag,q,c,hRun,hHalt,hClock,O,hUpper.trans hCap,?_⟩
  obtain ⟨tq,v,tf,w,hFirst,hFirstHalt,hFactor,hFactorHalt,hT,hTq,hTf,hFinal,Ow,hWUpper⟩:=hParts
  exact ⟨tq,v,tf,w,hFirst,hFirstHalt,hFactor,hFactorHalt,hT,hTq,hTf,hFinal,Ow,hWUpper.trans hCap⟩

end NLARootRecoveryPolynomialFrontier
end
