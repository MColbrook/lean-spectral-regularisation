module

/- Actual convolution words to every Taylor coefficient, by the counted
   reverse-factorial loop and the separately checked finite convolution identity. -/
public import SpectralRegularisation.Implementation.TaylorDescaleLoopWork
public import SpectralRegularisation.Implementation.TaylorConvolutionAlgebraWork

@[expose] public section

noncomputable section
namespace NLATaylorDescaleProgram
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLATaylorDescaleMachine NLATaylorConvolutionAlgebra

theorem descaleProgram_taylor_correct (m source output : ℕ) (p : ℂ[X]) (c : ℂ)
    (hDegree : p.natDegree ≤ m)
    (hSeparate : source+2*(m+1) ≤ output ∨ output+2*(m+1) ≤ source)
    (initial : MachineState) (hpc : initial.pc=0) (hN : initial.indices 0=m+1)
    (hSource : initial.indices 15=source) (hOutput : initial.indices 16=output)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=(weightedReverse m p*exponentialPrefix m c).coeff i) :
    ∃ ticks final, execute descaleProgram ticks initial=some final ∧ Halted descaleProgram final ∧
      final.pc=25 ∧ ticks ≤ 16*m+26 ∧ final.indices 0=m+1 ∧ final.indices 16=output ∧
      (∀ i < m+1, readComplex final.memory output i=(taylor c p).coeff i) ∧
      (∀ x, x < output ∨ output+2*(m+1) ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,final,he,hh,hp,ht,hCount,hCoeffs,hMem,hIdx,hReal⟩ :=
    NLATaylorDescaleLoop.descaleProgram_correct (m+1) source output
      (weightedReverse m p*exponentialPrefix m c).coeff hSeparate initial hpc hN hSource hOutput hWords
  refine ⟨ticks,final,he,hh,hp,by omega,hCount,(hIdx 16 (by decide)).trans hOutput,?_,hMem,hIdx,hReal⟩
  intro i hi
  have h := hCoeffs i hi
  rw [show m+1-1-i=m-i by omega] at h
  exact h.trans (taylor_from_convolution m i p c hDegree (by omega))

theorem descaleProgram_taylor_in_caller (before after : Program) (stop : Instruction)
    (m source output : ℕ) (p : ℂ[X]) (c : ℂ) (hDegree : p.natDegree ≤ m)
    (hSeparate : source+2*(m+1) ≤ output ∨ output+2*(m+1) ≤ source)
    (initial : MachineState) (hpc : initial.pc=before.length) (hN : initial.indices 0=m+1)
    (hSource : initial.indices 15=source) (hOutput : initial.indices 16=output)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=(weightedReverse m p*exponentialPrefix m c).coeff i) :
    ∃ ticks final, execute (embedProgram before descaleProgram after stop) ticks initial=some final ∧
      (embedProgram before descaleProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+25 ∧ ticks ≤ 16*m+26 ∧ final.indices 0=m+1 ∧ final.indices 16=output ∧
      (∀ i < m+1, readComplex final.memory output i=(taylor c p).coeff i) ∧
      (∀ x, x < output ∨ output+2*(m+1) ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r=initial.registers r) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hOut,hCoeffs,hMem,hIdx,hReal⟩ :=
    descaleProgram_taylor_correct m source output p c hDegree hSeparate start rfl hN hSource hOutput hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before descaleProgram after stop ticks start result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,embedProgram_halt_target before descaleProgram after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hCount,hOut,hCoeffs,hMem,hIdx,hReal⟩

end NLATaylorDescaleProgram
end
