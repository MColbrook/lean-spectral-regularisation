module

public import SpectralRegularisation.Implementation.BalancedRecoveryUniformClockWork

@[expose] public section

/-! Uniform local execution rate for the same fixed executable factor program.
All ordinary data, strict factor quality, parent caches and fresh spans are
retained; no future trace or clock witness is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryUniformExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional NLABalancedRecoveryCircleProgram NLARootCircleNormalizationMath
  NLABalancedRecoveryUniformClock
open scoped BigOperators

theorem recoveryProgram_cluster_with_rate (m bits k psrc B : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (hFactor : p=rootPolynomial a*rootPolynomial b)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=2) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute recoveryProgram ticks s=some final ∧
      Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18  := by
  obtain ⟨t,u,hRun,hHalt,hClock,O,hF,hG⟩:=
    NLABalancedRecoveryReservedBranches.recoveryProgram_cluster 4 2 m bits k psrc B (by decide) hk p hp hdp a b hFactor ha hb c hc hClose hpBefore s hpc hM hK hBits hSource hB hOriginal hTag hC hPW
  have hTime : (t:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 4 k+8*(k+1)+69+
      NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℕ) := by exact_mod_cast hClock
  exact ⟨t,u,hRun,hHalt,hTime.trans (cluster_clock_bound m bits k hm hk),O,hF,hG⟩

theorem recoveryProgram_cluster_in_caller_with_rate (m bits k psrc B : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (hFactor : p=rootPolynomial a*rootPolynomial b)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (before suffix : Program) (stop : Instruction) (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=2) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before recoveryProgram suffix stop) ticks s=some final ∧
      (embedProgram before recoveryProgram suffix stop)[final.pc]?=some stop ∧
      (ticks:ℝ) ≤ bound m bits ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18  := by
  obtain ⟨t,u,hRun,hHalt,hClock,O,hF,hG⟩:=
    NLABalancedRecoveryReservedBranches.recoveryProgram_cluster_in_caller 4 2 m bits k psrc B (by decide) hk p hp hdp a b hFactor ha hb c hc hClose hpBefore before suffix stop s hpc hM hK hBits hSource hB hOriginal hTag hC hPW
  have hTime : (t:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 4 k+8*(k+1)+69+
      NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℕ) := by exact_mod_cast hClock
  exact ⟨t,u,hRun,hHalt,hTime.trans (cluster_clock_bound m bits k hm hk),O,hF,hG⟩

theorem recoveryProgram_circle_with_rate (m bits k psrc B : ℕ)
    (hm : 2 ≤ m) (hk : k<m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (c : ℂ) (r sigma : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,(normalizedCircle m c r p).IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (roots : Fin m→ℂ)
    (hNormalized : normalizedCircle m c r p=rootPolynomial roots)
    (hFactor : p=rootPolynomial (fun i=>c+(r:ℂ)*roots i))
    (hInside : ∀ i:Fin m,i.val<k → ‖roots i‖ ≤ 1-sigma)
    (hOutside : ∀ i:Fin m,k ≤ i.val → 1+sigma ≤ ‖roots i‖)
    (hUnit : ∀ i,‖c+(r:ℂ)*roots i‖ ≤ 1)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=1) (hC : centre s=c) (hR : radius s=r)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final q,
      execute recoveryProgram ticks s=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ bound m bits ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18  := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hF,hG⟩:=
    NLABalancedRecoveryReservedBranches.recoveryProgram_circle 4 2 m bits k psrc B (by decide) (by decide) hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor hInside hOutside hUnit hpBefore s hpc hM hK hBits hSource hB hOriginal hTag hC hR hPW
  exact ⟨t,u,q,hRun,hHalt,hClock.trans (circle_clock_bound m bits k hm (by omega)),O,hF,hG⟩

theorem recoveryProgram_circle_in_caller_with_rate (m bits k psrc B : ℕ)
    (hm : 2 ≤ m) (hk : k<m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (c : ℂ) (r sigma : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,(normalizedCircle m c r p).IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (roots : Fin m→ℂ)
    (hNormalized : normalizedCircle m c r p=rootPolynomial roots)
    (hFactor : p=rootPolynomial (fun i=>c+(r:ℂ)*roots i))
    (hInside : ∀ i:Fin m,i.val<k → ‖roots i‖ ≤ 1-sigma)
    (hOutside : ∀ i:Fin m,k ≤ i.val → 1+sigma ≤ ‖roots i‖)
    (hUnit : ∀ i,‖c+(r:ℂ)*roots i‖ ≤ 1)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (before suffix : Program) (stop : Instruction) (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=1) (hC : centre s=c) (hR : radius s=r)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final q,
      execute (embedProgram before recoveryProgram suffix stop) ticks s=some final ∧ (embedProgram before recoveryProgram suffix stop)[final.pc]?=some stop ∧
      (ticks:ℝ) ≤ bound m bits ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18  := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hF,hG⟩:=
    NLABalancedRecoveryReservedBranches.recoveryProgram_circle_in_caller 4 2 m bits k psrc B (by decide) (by decide) hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor hInside hOutside hUnit hpBefore before suffix stop s hpc hM hK hBits hSource hB hOriginal hTag hC hR hPW
  exact ⟨t,u,q,hRun,hHalt,hClock.trans (circle_clock_bound m bits k hm (by omega)),O,hF,hG⟩

end NLABalancedRecoveryUniformExecution
end
