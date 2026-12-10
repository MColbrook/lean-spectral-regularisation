module

/- Attributed source port of PolynomialArrayInterpolationCallerWork; original pinned source SHA256 40b18d00c9ca75d75a902912b055a7937af1e187fdc7e3c19366cffe42c015ef. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationCaller
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData
open NLAFFTClientPolynomialArrayInterpolationInvariant NLAFFTClientPolynomialArrayInterpolationLoop

theorem arrayProgram_in_caller (before after : Program) (stop : Instruction)
    (k E L source output : ℕ) (hk : 32 ≤ k)
    (s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hpc : s.pc=before.length) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute (embedProgram before (arrayProgram k) after stop) ticks s=some t ∧
      (embedProgram before (arrayProgram k) after stop)[t.pc]?=some stop ∧
      ticks ≤ E*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+45)+19 ∧
      Completed t.memory s.memory source output E E L ∧
      (∀ z, z<output → t.memory z=s.memory z) ∧
      (∀ z, (z<output ∨ valuesEnd output E L ≤ z) →
        (z<temporaryValues output E L ∨ endAddress k output E L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh,ht,hCoeffs,hBeforeMem,hMem,hIdx,hReals⟩ :=
    arrayProgram_correct k E L source output hk initial hBefore rfl hE hL hSource hOutput
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,ht,hCoeffs,hBeforeMem,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before (arrayProgram k) after stop ticks initial t he
  · exact embedProgram_halt_target before (arrayProgram k) after stop t hh

end NLAFFTClientPolynomialArrayInterpolationCaller
