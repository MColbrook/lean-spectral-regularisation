module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerExecutionWork

@[expose] public section

/-! Arbitrary fetched-stop caller for the ordinary denominator frontend.
The supplied caller stop is fetched but not executed; relocation alters
only program counters, preserving the charged trace and coefficient row. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerExecution

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m K source B : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSeparate : source+2*(m+1)≤B) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 32000=m) (hK : s.indices 32001=K)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    ∃ ticks final,execute (embedProgram before (rootProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 9 ∧ ticks≤rootClock radix m K ∧
      final.indices 0=m ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix m B ∧
      (∀ i < m,readComplex final.memory B i=((1+Polynomial.X^(2^K))%S).coeff i) ∧
      (∀ x,x < B ∨ workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → r∉indexScratch → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,hRun,hClock,hHalt,hEnd,hCount,hBase,hFront,hRow,hMem,hIdx,hReal⟩:=
    rootProgram_correct radix m K source B hk hm S hS hDegree hSeparate {s with pc:=0}
      rfl hM hK hSource hB hWords
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (rootProgram radix) after stop ticks
    {s with pc:=0} result hRun
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hEnd,hClock,hCount,hBase,hFront,hRow,hMem,hIdx,hReal⟩

end NLADyadicRecoveryPowerCaller
end
