module

/- Attributed source port of BatchedGeneralQWordSubtractWork; original pinned source SHA256 914ac83ea951407a7f4f37846c923e71a4923e030115501fbe683655bc946461. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.RealWordSubtractWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

/-! The exact old sixteen-entry subtraction program, source-replayed in the
accepted profile with zero repeated credit, reads 2N ordinary real words.
This view exposes their genuine interleaved complex difference. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQWordSubtract
open DeterministicSpectralRegularisation NLARealWordSubtract

theorem subtract_complex_correct (N left right output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hN : s.indices 0=2*N) (hLeft : s.indices 15=left)
    (hRight : s.indices 16=right) (hOutput : s.indices 17=output)
    (hSeparateLeft : output+2*N ≤ left ∨ left+2*N ≤ output)
    (hSeparateRight : output+2*N ≤ right ∨ right+2*N ≤ output) :
    ∃ ticks t,execute subtractProgram ticks s=some t ∧ Halted subtractProgram t ∧
      ticks  ≤  18*N+7 ∧
      (∀ k<N,NLAPolynomialDegree.readComplex t.memory output k=
        NLAPolynomialDegree.readComplex s.memory left k-NLAPolynomialDegree.readComplex s.memory right k) ∧
      (∀ z,z<output ∨ output+2*N ≤ z → t.memory z=s.memory z) ∧ t.indices 0=2*N ∧
      (∀ i,7  ≤  i → t.indices i=s.indices i) ∧ (∀ i,3  ≤  i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,_pc,ct,words,mt,tn,it,rt⟩:=subtractProgram_correct (2*N) left right output
    s hp hN hLeft hRight hOutput hSeparateLeft hSeparateRight
  refine ⟨ticks,t,et,ht,by omega,?_,mt,tn,it,rt⟩
  intro k hk
  have re:=words (2*k) (by omega)
  have im : t.memory (output+2*k+1)=s.memory (left+2*k+1)-s.memory (right+2*k+1) := by
    simpa only [Nat.add_assoc] using words (2*k+1) (by omega)
  change (⟨t.memory (output+2*k),t.memory (output+2*k+1)⟩:ℂ)=_
  rw [re,im]
  rfl

theorem subtract_complex_in_caller (before after : Program) (stop : Instruction)
    (N left right output : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hN : s.indices 0=2*N) (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hOutput : s.indices 17=output)
    (hSeparateLeft : output+2*N ≤ left ∨ left+2*N ≤ output)
    (hSeparateRight : output+2*N ≤ right ∨ right+2*N ≤ output) :
    ∃ ticks t,execute (embedProgram before subtractProgram after stop) ticks s=some t ∧
      (embedProgram before subtractProgram after stop)[t.pc]?=some stop ∧ ticks  ≤  18*N+7 ∧
      (∀ k<N,NLAPolynomialDegree.readComplex t.memory output k=
        NLAPolynomialDegree.readComplex s.memory left k-NLAPolynomialDegree.readComplex s.memory right k) ∧
      (∀ z,z<output ∨ output+2*N ≤ z → t.memory z=s.memory z) ∧ t.indices 0=2*N ∧
      (∀ i,7  ≤  i → t.indices i=s.indices i) ∧ (∀ i,3  ≤  i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,cu,uu,mu,un,iu,ru⟩:=subtract_complex_correct N left right output
    initial rfl hN hLeft hRight hOutput hSeparateLeft hSeparateRight
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,uu,mu,un,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before subtractProgram after stop ticks initial u eu
  · exact embedProgram_halt_target before subtractProgram after stop u hu

end NLAFFTClientBatchedGeneralQWordSubtract
