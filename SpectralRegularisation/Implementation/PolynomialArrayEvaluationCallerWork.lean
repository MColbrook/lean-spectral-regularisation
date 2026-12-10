module

public import SpectralRegularisation.Implementation.PolynomialArrayEvaluationLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialArrayEvaluationCaller
open DeterministicSpectralRegularisation
open NLAPolynomialArrayEvaluationProgram NLAPolynomialArrayEvaluationData
open NLAPolynomialArrayEvaluationInvariant NLAPolynomialArrayEvaluationLoop

theorem arrayProgram_in_caller (before after : Program) (stop : Instruction)
    (k E N m cb ob nb B : ℕ) (hk : 2 ≤ k)
    (p : ℕ → Polynomial ℂ) (s : MachineState) (hInputs : Inputs E N m cb ob nb B p s)
    (hpc : s.pc=before.length) (hE : s.indices 0=E) (hN : s.indices 1=N)
    (hm : s.indices 2=m) (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    ∃ ticks t, execute (embedProgram before (arrayProgram k) after stop) ticks s=some t ∧
      (embedProgram before (arrayProgram k) after stop)[t.pc]?=some stop ∧
      ticks ≤ E*(NLAPolynomialMultipointExecution.multipointClock k N m+19*m+34)+14 ∧
      Values t.memory ob E m p ∧ Coefficients t.memory cb E N p ∧
      (∀ z, (z<ob ∨ ob+2*E*m ≤ z) → (z<nb ∨ nb+2*m ≤ z) →
        (z<B ∨ NLAIntegerNodeMultipoint.endAddress k N m B ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let source : MachineState := {s with pc:=0}
  have hInputSource : Inputs E N m cb ob nb B p source := by
    rcases hInputs with ⟨hd,hc,hcb,hob,hsep,hnb⟩
    exact ⟨hd,hc,hcb,hob,hsep,hnb⟩
  obtain ⟨ticks,t,he,hh,ht,hValues,hCoefficients,hMem,hIdx,hReals⟩ :=
    arrayProgram_correct k E N m cb ob nb B hk p source hInputSource rfl hE hN hm hcb hob hnb hB
  have hStart : relocateState before.length source=s := by
    cases s
    simp_all only [source,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,ht,hValues,hCoefficients,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before (arrayProgram k) after stop ticks source t he
  · exact embedProgram_halt_target before (arrayProgram k) after stop t hh

end NLAPolynomialArrayEvaluationCaller
