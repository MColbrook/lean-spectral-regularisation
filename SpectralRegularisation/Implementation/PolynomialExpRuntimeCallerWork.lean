module

public import SpectralRegularisation.Implementation.PolynomialExpRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpRuntimeCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialClientRuntime
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpRuntime

theorem rootProgram_in_caller_cost (before after : Program) (stop : Instruction)
    (a M N source output B : ℕ) (ha : 0<a)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (g : Polynomial ℂ) (hg : g.degree<(M:WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=g.coeff i) :
    let d := Nat.clog 2 (max M N)
    let P := 2^d
    ∃ ticks final, execute (embedProgram before (rootProgram (2^a)) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram (2^a)) after stop)[final.pc]?=some stop ∧
      (ticks:ℝ)≤clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)^2*(M+N+2:ℕ)^exponent a ∧
      final.indices 0=N ∧ final.indices 16=output ∧ final.indices 5010=P ∧ final.indices 5018=workspaceEnd (2^a) P B ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (NLAFormalLogExp.expOf (g : PowerSeries ℂ))).coeff i) ∧
      (∀ i<M, readComplex final.memory source i=g.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd (2^a) P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  have hk : 2≤2^a := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
    simpa only [pow_one] using h
  obtain ⟨ticks,final,he,hStop,hp,ht,hCount,hOut,hCapacity,hEnd,hMP,hNP,hP,hUpper,hw,hInput,hm,hi,hr⟩ :=
    NLAPolynomialExpCaller.rootProgram_in_caller before after stop (2^a) M N source output B hk
      hSourceBefore hOutputBefore hSeparate g hg hg0 s hpc hM hN hSource hOutput hB hWords
  have hBound : (ticks:ℝ)≤clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)^2*(M+N+2:ℕ)^exponent a :=
    (by exact_mod_cast ht : (ticks:ℝ)≤NLAPolynomialExpExecution.expClock (2^a) M N).trans (expClock_bound a M N ha)
  exact ⟨ticks,final,he,hStop,hBound,hCount,hOut,hCapacity,hEnd,hMP,hNP,hP,hUpper,hw,hInput,hm,hi,hr⟩

end NLAPolynomialExpRuntimeCaller
