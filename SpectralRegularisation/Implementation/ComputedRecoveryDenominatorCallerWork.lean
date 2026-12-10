module

public import SpectralRegularisation.Implementation.ComputedRecoveryDenominatorExecutionWork

@[expose] public section

/-! Fetched-stop caller for computed-depth ordinary denominator execution. -/
noncomputable section
set_option autoImplicit false
namespace NLAComputedRecoveryDenominatorCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAComputedRecoveryDenominatorProgram NLAComputedRecoveryDenominatorExecution

theorem computedProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m b source B : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSeparate : source+2*(m+1)≤B) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let bits:=b+40*m+40+Nat.clog 2 (m+1)
    let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
    let K:=Nat.clog 2 Q
    ∃ ticks final,execute (embedProgram before (computedProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (computedProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+(49+NLADyadicRecoveryPowerProgram.address radix 9) ∧
      ticks≤3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*K+43+
        NLADyadicRecoveryPowerProgram.rootClock radix m K ∧
      final.indices 0=m ∧ final.indices 16=B ∧
      final.indices 17=NLADyadicRecoveryPowerProgram.workspaceEnd radix m B ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ i < m,readComplex final.memory B i=((1+Polynomial.X^(2^K))%S).coeff i) ∧
      (∀ x,x < B ∨ NLADyadicRecoveryPowerProgram.workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  dsimp only
  obtain ⟨ticks,result,hRun,hClock,hHalt,hEnd,hCount,hBase,hFront,hK,hN,hBits',hRow,hMem,hIdx,hReal⟩:=
    computedProgram_correct radix m b source B hk hm S hS hDegree hSeparate {s with pc:=0}
      rfl hM hBits hSource hB hWords
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (computedProgram radix) after stop ticks {s with pc:=0} result hRun
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hEnd,hClock,hCount,hBase,hFront,hK,hN,hBits',hRow,hMem,hIdx,hReal⟩

end NLAComputedRecoveryDenominatorCaller
end
