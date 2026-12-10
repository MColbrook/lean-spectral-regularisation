module

public import SpectralRegularisation.Implementation.ComputedRecoveryDenominatorProgramWork

@[expose] public section

/-! Actual coefficient-error bits -> computed K -> ordinary denominator row.
The precision prefix supplies the polynomial loop's K; no logarithm, power,
residue, backend or execution witness is an input at this boundary. -/
noncomputable section
set_option autoImplicit false
namespace NLAComputedRecoveryDenominatorExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAComputedRecoveryDenominatorProgram

theorem computedProgram_correct (radix m b source B : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSeparate : source+2*(m+1)≤B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let bits:=b+40*m+40+Nat.clog 2 (m+1)
    let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
    let K:=Nat.clog 2 Q
    ∃ ticks final,execute (computedProgram radix) ticks s=some final ∧
      ticks≤3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*K+43+
        NLADyadicRecoveryPowerProgram.rootClock radix m K ∧
      Halted (computedProgram radix) final ∧
      final.pc=49+NLADyadicRecoveryPowerProgram.address radix 9 ∧
      final.indices 0=m ∧ final.indices 16=B ∧
      final.indices 17=NLADyadicRecoveryPowerProgram.workspaceEnd radix m B ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ i < m,readComplex final.memory B i=((1+Polynomial.X^(2^K))%S).coeff i) ∧
      (∀ x,x < B ∨ NLADyadicRecoveryPowerProgram.workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  dsimp only
  let bits:=b+40*m+40+Nat.clog 2 (m+1)
  let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
  let K:=Nat.clog 2 Q
  let depthTicks:=3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*K+42
  obtain ⟨u,hDepth,hDepthHalt,hDepthEnd,hCache,hComputedBits,hK,hN,hBound,hPos,hDepthMem,hDepthReal,hDepthIdx⟩:=
    NLABalancedRecoveryDepthExecution.depthProgram_correct m b source B {s with pc:=0}
      rfl hM hBits hSource hB
  have hStart : relocateState 0 {s with pc:=0}=s := by
    change {s with pc:=0}=s
    rw [←hpc]
  have hFirst:=embedProgram_execute [] NLABalancedRecoveryDepthProgram.depthProgram
    ((NLADyadicRecoveryPowerProgram.rootProgram radix).map (relocateInstruction 49 .halt))
    depthReturn depthTicks {s with pc:=0} u hDepth
  rw [←as_depth_embed radix] at hFirst
  simp only [List.length_nil] at hFirst
  rw [hStart] at hFirst
  have hJump:=depth_jump radix u hDepthHalt
  let v:=jumpState u
  have hPrefix:=NLAScalarTrialSelector.execute_trans _ depthTicks 1 s (relocateState 0 u) v hFirst hJump
  have hVWords : ∀ i < m+1,readComplex v.memory source i=S.coeff i := by
    change ∀ i < m+1,readComplex u.memory source i=S.coeff i
    rw [hDepthMem]
    exact hWords
  obtain ⟨t,final,hRoot,hFetch,hEnd,hClock,hCount,hBase,hFront,hResult,hMem,hIdx,hReal⟩:=
    NLADyadicRecoveryPowerCaller.rootProgram_in_caller depthPrefix [] .halt radix m K source B hk hm
      S hS hDegree hSeparate v (by simp [v,jumpState,depthPrefix_length])
      hCache.dimension hK hCache.source hCache.arena hVWords
  have hAll:=NLAScalarTrialSelector.execute_trans (computedProgram radix) (depthTicks+1) t s v final hPrefix hRoot
  have hFinalK : final.indices 32001=K :=
    (hIdx 32001 (by decide) (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hK
  have hFinalN : final.indices 32012=2^K := by
    have hf:=(hIdx 32012 (by decide) (by simp [NLADyadicRecoveryPowerExecution.indexScratch]))
    exact hf.trans (hN.trans (congrArg (fun n : ℕ=>2^n) hK))
  have hFinalBits : final.indices 32010=b :=
    (hIdx 32010 (by decide) (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hCache.bits
  refine ⟨depthTicks+1+t,final,hAll,?_,hFetch,?_,hCount,hBase,hFront,hFinalK,hFinalN,hFinalBits,
    hResult,?_,?_,?_⟩
  · change depthTicks+1+t≤depthTicks+1+NLADyadicRecoveryPowerProgram.rootClock radix m K
    exact Nat.add_le_add_left hClock _
  · simpa only [depthPrefix_length] using hEnd
  · intro x hx
    exact (hMem x hx).trans (congrFun hDepthMem x)
  · intro r hr hNotDepth hNotPower
    exact (hIdx r hr hNotPower).trans (hDepthIdx r hNotDepth)
  · intro r hr
    exact (hReal r hr).trans (congrFun hDepthReal r)

end NLAComputedRecoveryDenominatorExecution
end
