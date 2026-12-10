module

/- Attributed source port of PolynomialTallSkinnyCorrectCallerWork; original pinned source SHA256 f3a6d78918299b7cd10c8c64fc1c76bd106f87401aa773292bd4ba583a62de65. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCorrectnessWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyCorrectCaller
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyExecution NLAFFTClientPolynomialTallSkinnyInnerLoop
open NLAFFTClientPolynomialTallSkinnyCorrectness
variable {q R : ℕ}

theorem tallSkinnyProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState)
    (hpc : s.pc=before.length) (hi : Inputs L s) (hw : 0 < L.order)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output)
    (hRightInput : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output) :
    ∃ ticks t, execute (embedProgram before (tallSkinnyProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (tallSkinnyProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 23 ∧ ticks ≤ gridClock K q R L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L ∧
      (∀ z, (z < L.output ∨ outputEnd L ≤ z) →
        (z < L.arena ∨ arenaEnd K q R L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
  obtain ⟨ticks,t,he,hh,hpt,ht,hUpdated,h0,h1,h2,h15,h16,hm,hidx,hr⟩:=
    tallSkinnyProgram_correct K scheme hK hq L initial rfl hiInitial hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hUpdated,h0,h1,h2,h15,h16,hm,hidx,hr⟩
  · simpa only [hStart] using embedProgram_execute before (tallSkinnyProgram K scheme) after stop ticks initial t he
  · exact embedProgram_halt_target before (tallSkinnyProgram K scheme) after stop t hh
  · change before.length+t.pc=before.length+address K scheme 23
    rw [hpt]

end NLAFFTClientPolynomialTallSkinnyCorrectCaller
