module

public import SpectralRegularisation.Implementation.BalancedRecoveryNegativeIntegralExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryExpReverseExecutionWork

@[expose] public section

/-! Actual ordinary power-sum row -> computed negative integral -> concrete
finite exp -> padded reversal. No log/exp/factor table or trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorFromRow
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence

def rootProgram (radix : ℕ) : Program :=
  sequenceProgram NLABalancedRecoveryNegativeIntegralProgram.rootProgram
    (NLABalancedRecoveryExpReverseProgram.rootProgram radix)

theorem rootProgram_correct (radix k source B : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (hSeparate : source+2*(k+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hk : s.indices 32009=k)
    (hSource : s.indices 16=source) (hB : s.indices 17=B)
    (hWords : ∀ i<k+1,readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧ Halted (rootProgram radix) final ∧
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
  obtain ⟨ti,u,hIRun,hIHalt,hIClock,hICount,hIOut,hIFront,hIWords,hIMemory,hIIndices,hIReals⟩:=
    NLABalancedRecoveryNegativeIntegralExecution.rootProgram_correct k source B p hSeparate s hpc hk hSource hB hWords
  let g:ℂ[X]:=-NLAPolynomialPrefixIntegral.integratePrefix k p.divX
  have hg : g.degree < ((k+1:ℕ):WithBot ℕ) := by
    simpa only [g,degree_neg] using NLAPolynomialPrefixIntegral.integratePrefix_degree k p.divX
  have hg0 : g.coeff 0=0 := by simp [g,NLAPolynomialPrefixIntegral.coeff_zero]
  have hUK : u.indices 32009=k := (hIIndices 32009 (by decide) (by decide)).trans hk
  obtain ⟨te,v,hERun,hEHalt,hEClock,hECount,hEOut,hEFront,hEWords,hEMemory,hEIndices,hEReals⟩:=
    NLABalancedRecoveryExpReverseExecution.rootProgram_correct radix k B hRadix g hg hg0
      {u with pc:=0} rfl hUK hIOut hIWords
  have hAll:=execute_sequence NLABalancedRecoveryNegativeIntegralProgram.rootProgram
    (NLABalancedRecoveryExpReverseProgram.rootProgram radix) s u v ti te hIRun hIHalt hERun
  let final:=relocateState NLABalancedRecoveryNegativeIntegralProgram.rootProgram.length v
  refine ⟨ti+1+te,final,hAll,halted_sequence _ _ v hEHalt,?_,hECount,hEOut,hEFront,by simpa only [final,relocateState,g,Polynomial.coe_neg] using hEWords,?_,?_,?_⟩
  · omega
  · intro addr haddr
    change v.memory addr=s.memory addr
    rw [hEMemory addr haddr]
    have hBW : B+2*(k+1) ≤ NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k B := by
      unfold NLABalancedRecoveryExpReverseProgram.workspaceEnd NLAPolynomialExpLayout.workspaceEnd
      omega
    exact hIMemory addr (by omega)
  · intro j hj hnot
    have hE : j∉[32013,32014,32015,32022,32023,32024,32025,32026,32027] := by simp_all
    have hI : j∉[32013,32014,32015,32020,32021,32022,32023,15,16,17] := by
      have hj15 : j≠15 := by omega
      have hj16 : j≠16 := by omega
      have hj17 : j≠17 := by omega
      simp_all
    change v.indices j=s.indices j
    rw [hEIndices j hj hE,hIIndices j (by omega) hI]
  · intro j hj
    change v.registers j=s.registers j
    rw [hEReals j hj,hIReals j (by omega)]

end NLABalancedRecoveryFactorFromRow
end
