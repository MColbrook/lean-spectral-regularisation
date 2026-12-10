module

/- Attributed source port of CauchyQuotientBatchCallerWork; original pinned source SHA256 f93a00fac5620516bf85dc2dbb36ff934f0cfd38a3a8d31f182f11ce3b53ab7e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchLoopWork

@[expose] public section
noncomputable section
namespace NLAFFTClientCauchyQuotientBatchCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLACauchyQuotientBatchProgram NLAFFTClientCauchyQuotientBatchInvariant NLACauchyQuotientBatchClock NLAFFTClientCauchyQuotientBatchLoop

theorem batchProgram_length : batchProgram.length=70 := by decide

theorem batchProgram_in_caller (before after : Program) (stop : Instruction)
    (rows n denominator source output arena : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=source)
    (h16 : s.indices 16=denominator) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hDen : ∀ i<n,readComplex s.memory denominator i≠0) :
    ∃ ticks t,execute (embedProgram before batchProgram after stop) ticks s=some t ∧
      (embedProgram before batchProgram after stop)[t.pc]?=some stop ∧ ticks ≤ batchClock rows n ∧
      t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧ t.indices 16=output+rows*(2*n) ∧
      (∀ row<rows,∀ i<n,readComplex t.memory output (row*n+i)=rowQuotient s.memory source denominator n row i) ∧
      (∀ z,(z<output ∨ output+rows*(2*n) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,36200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,8 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,_pu,cu,u0,u1,u15,u16,vu,mu,iu,ru⟩:=batchProgram_correct rows n denominator source output arena
    initial rfl h0 h1 h15 h16 h17 h18 hSourceBefore hDenBefore hDen
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,u0,u1,u15,u16,vu,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before batchProgram after stop ticks initial u eu
  · exact embedProgram_halt_target before batchProgram after stop u hu

theorem batchProgram_in_caller_linear (before after : Program) (stop : Instruction)
    (rows n denominator source output arena : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=source)
    (h16 : s.indices 16=denominator) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hDen : ∀ i<n,readComplex s.memory denominator i≠0) :
    ∃ ticks t,execute (embedProgram before batchProgram after stop) ticks s=some t ∧
      (embedProgram before batchProgram after stop)[t.pc]?=some stop ∧ ticks ≤ 70*(rows+1)*(n+1) ∧
      t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧ t.indices 16=output+rows*(2*n) ∧
      (∀ row<rows,∀ i<n,readComplex t.memory output (row*n+i)=rowQuotient s.memory source denominator n row i) ∧
      (∀ z,(z<output ∨ output+rows*(2*n) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,36200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,8 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,ct,t0,t1,t15,t16,vt,mt,it,rt⟩:=batchProgram_in_caller before after stop
    rows n denominator source output arena s hp h0 h1 h15 h16 h17 h18 hSourceBefore hDenBefore hDen
  exact ⟨ticks,t,et,ht,ct.trans (batchClock_le_linear rows n),t0,t1,t15,t16,vt,mt,it,rt⟩
end NLAFFTClientCauchyQuotientBatchCaller
