module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorClusterWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorCircleWork
public import SpectralRegularisation.Implementation.BalancedRecoveryReservedOutputWork

@[expose] public section

/-! Complete ordinary-input standalone and arbitrary-caller endpoints of the
SAME fixed program, including strict factor quality and both fresh spans. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryReservedBranches
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryFactorProgram NLABalancedRecoveryFactorOutput
  NLABalancedRecoveryReservedOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional NLABalancedRecoveryCircleProgram NLARootCircleNormalizationMath
open scoped BigOperators

theorem recoveryProgram_cluster (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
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
    ∃ ticks final,execute (recoveryProgram radix power) ticks s=some final ∧
      Halted (recoveryProgram radix power) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+69+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 := by
  obtain ⟨t,u,hRun,hHalt,hClock,O⟩:=
    NLABalancedRecoveryFactorCluster.factorProgram_cluster radix power m bits k psrc B hRadix hk p hp hdp a b hFactor ha hb c hc hClose hpBefore
      s hpc hM hK hBits hSource hB hOriginal hTag hC hPW
  obtain ⟨T,v,hVRun,hVHalt,hT,hOutput,hF,hG⟩:=append_reserve
    radix power m k bits 2 psrc B t p ((X-C c)^k) c s u hRun hHalt O
  exact ⟨T,v,hVRun,hVHalt,by omega,hOutput,hF,hG⟩

theorem recoveryProgram_cluster_in_caller (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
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
    ∃ ticks final,execute (embedProgram before (recoveryProgram radix power) suffix stop) ticks s=some final ∧
      (embedProgram before (recoveryProgram radix power) suffix stop)[final.pc]?=some stop ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+69+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 := by
  obtain ⟨t,u,hRun,hHalt,hClock,O,hF,hG⟩:=recoveryProgram_cluster radix power m bits k psrc B hRadix hk p hp hdp a b hFactor ha hb c hc hClose hpBefore
    {s with pc:=0} rfl hM hK hBits hSource hB hOriginal hTag hC hPW
  have hEmbed:=embedProgram_execute before (recoveryProgram radix power) suffix stop t {s with pc:=0} u hRun
  have hInitial : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length}=s
    rw [←hpc]
  rw [hInitial] at hEmbed
  have hStop:=embedProgram_halt_target before (recoveryProgram radix power) suffix stop u hHalt
  have hOutput:=Output.pc_transfer O s.pc (before.length+u.pc)
  refine ⟨t,relocateState before.length u,hEmbed,hStop,hClock,?_,hF,hG⟩
  simpa only [relocateState] using hOutput

theorem recoveryProgram_circle (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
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
      execute (recoveryProgram radix power) ticks s=some final ∧ Halted (recoveryProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        (NLARootCirclePreparationExecution.preparationClock radix m+
          (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+25+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O⟩:=
    NLABalancedRecoveryFactorCircle.factorProgram_circle radix power m bits k psrc B hRadix hPower hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor hInside hOutside hUnit hpBefore
      s hpc hM hK hBits hSource hB hOriginal hTag hC hR hPW
  obtain ⟨T,v,hVRun,hVHalt,hT,hOutput,hF,hG⟩:=append_reserve
    radix power m k bits 1 psrc B t p q c s u hRun hHalt O
  refine ⟨T,v,q,hVRun,hVHalt,?_,hOutput,hF,hG⟩
  have hTR : (T:ℝ) ≤ (t:ℝ)+13 := by exact_mod_cast hT
  push_cast at hClock ⊢
  linarith only [hClock,hTR]

theorem recoveryProgram_circle_in_caller (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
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
      execute (embedProgram before (recoveryProgram radix power) suffix stop) ticks s=some final ∧ (embedProgram before (recoveryProgram radix power) suffix stop)[final.pc]?=some stop ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        (NLARootCirclePreparationExecution.preparationClock radix m+
          (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+25+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hF,hG⟩:=recoveryProgram_circle radix power m bits k psrc B hRadix hPower hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor hInside hOutside hUnit hpBefore
    {s with pc:=0} rfl hM hK hBits hSource hB hOriginal hTag hC hR hPW
  have hEmbed:=embedProgram_execute before (recoveryProgram radix power) suffix stop t {s with pc:=0} u hRun
  have hInitial : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length}=s
    rw [←hpc]
  rw [hInitial] at hEmbed
  have hStop:=embedProgram_halt_target before (recoveryProgram radix power) suffix stop u hHalt
  have hOutput:=Output.pc_transfer O s.pc (before.length+u.pc)
  refine ⟨t,relocateState before.length u,q,hEmbed,hStop,hClock,?_,hF,hG⟩
  simpa only [relocateState] using hOutput

end NLABalancedRecoveryReservedBranches
end
