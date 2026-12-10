module

/- Attributed source port of BatchedCoreCrossPackingCallerWork; original pinned source SHA256 0e7869e88dcfa112eb122d2e7fb9c0c99e3bb98e3aea7e96d89130eb2522cf1e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreCrossPackingProgram NLAFFTClientBatchedCoreCrossPackingExecution

theorem packingProgram_in_caller (before after : Program) (stop : Instruction)
    (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (hVBefore : vs+4*h*(a*g) ≤ vo) (hWBefore : ws+4*h*(b*g) ≤ vo)
    (hOutputs : vo+4*h*(a*g) ≤ wo) (hpc : s.pc=before.length)
    (ha : s.indices 0=a) (hb : s.indices 1=b) (hg : s.indices 2=g) (hh : s.indices 3=h)
    (hvs : s.indices 15=vs) (hws : s.indices 16=ws)
    (hvo : s.indices 17=vo) (hwo : s.indices 18=wo) :
    ∃ ticks t, execute (embedProgram before packingProgram after stop) ticks s=some t ∧
      (embedProgram before packingProgram after stop)[t.pc]?=some stop ∧
      ticks ≤ 24*h*(a*g)+(b*g)*(24*h+26)+52 ∧
      (∀ z<4*h*(a*g), t.memory (vo+z)=s.memory (vs+z)) ∧
      NLAFFTClientBatchedCoreHalfSwapData.Swapped t.memory s.memory ws wo (b*g) h ∧
      t.indices 0=a ∧ t.indices 1=b ∧ t.indices 2=2*g ∧ t.indices 3=h ∧
      t.indices 15=vo ∧ t.indices 16=wo ∧
      (∀ z, (z<vo ∨ vo+4*h*(a*g) ≤ z) →
        (z<wo ∨ wo+4*h*(b*g) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 12600 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh',ht,hV,hW,h0,h1,h2,h3,h15,h16,hMem,hIdx,hReals⟩ :=
    packingProgram_correct a b g h vs ws vo wo initial hVBefore hWBefore hOutputs rfl
      ha hb hg hh hvs hws hvo hwo
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,ht,hV,hW,h0,h1,h2,h3,h15,h16,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before packingProgram after stop ticks initial t he
  · exact embedProgram_halt_target before packingProgram after stop t hh'

end NLAFFTClientBatchedCoreCrossPackingCaller
