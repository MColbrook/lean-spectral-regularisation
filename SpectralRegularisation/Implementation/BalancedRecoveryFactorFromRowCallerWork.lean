module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorFromRowWork

@[expose] public section

/-! Arbitrary caller, with the stop fetched and not executed. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorFromRowCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryFactorFromRow

theorem rootProgram_in_caller (before after : Program) (stop : Instruction) (radix k source B : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (hSeparate : source+2*(k+1) ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hk : s.indices 32009=k)
    (hSource : s.indices 16=source) (hB : s.indices 17=B)
    (hWords : ∀ i<k+1,readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before (rootProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram radix) after stop)[final.pc]?=some stop ∧
      ticks ≤ 32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k ∧
      final.indices 0=k+1 ∧ final.indices 16=B ∧
      final.indices 17=NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k B ∧
      (∀ i<k+1,readComplex final.memory B i=
        (Polynomial.reflect k (PowerSeries.trunc (k+1)
          (NLAFormalLogExp.expOf ((-NLAPolynomialPrefixIntegral.integratePrefix k p.divX):PowerSeries ℂ)))).coeff i) ∧
      (∀ x,x<B ∨ NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,5050 ≤ i → i∉[32013,32014,32015,32020,32021,32022,32023,32024,32025,32026,32027] →
        final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,f,he,hh,hClock,hCount,hOut,hEnd,hResult,hMemory,hIndices,hReals⟩:=
    rootProgram_correct radix k source B hRadix p hSeparate initial rfl hk hSource hB hWords
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length f,?_,?_,hClock,hCount,hOut,hEnd,hResult,hMemory,hIndices,hReals⟩
  · simpa only [hStart] using embedProgram_execute before (rootProgram radix) after stop ticks initial f he
  · exact embedProgram_halt_target before (rootProgram radix) after stop f hh

end NLABalancedRecoveryFactorFromRowCaller
end
