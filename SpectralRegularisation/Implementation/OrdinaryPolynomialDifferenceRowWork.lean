module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryPolynomialDifferenceRow
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem differenceProgram_correct (count left right output : ℕ) (s : MachineState)
    (hp : s.pc=0) (h0 : s.indices 0=2*count)
    (h15 : s.indices 15=left) (h16 : s.indices 16=right) (h17 : s.indices 17=output)
    (hLeft : output+2*count≤ left ∨ left+2*count≤ output)
    (hRight : output+2*count≤ right ∨ right+2*count≤ output) :
    ∃ticks final,execute NLARealWordSubtract.subtractProgram ticks s=some final ∧
      Halted NLARealWordSubtract.subtractProgram final ∧
      (∀i,i< count → readComplex final.memory output i=
        readComplex s.memory left i-readComplex s.memory right i) ∧
      (∀x,x< output ∨ output+2*count≤ x → final.memory x=s.memory x) ∧
      (∀i,7≤ i → final.indices i=s.indices i) ∧
      (∀i,3≤ i → final.registers i=s.registers i) ∧ ticks≤18*count+7 := by
  obtain ⟨ticks,final,he,hh,hpc,hClock,hWords,hMemory,hCount,hIndices,hReals⟩:=
    NLARealWordSubtract.subtractProgram_correct (2*count) left right output
      s hp h0 h15 h16 h17 hLeft hRight
  refine ⟨ticks,final,he,hh,?_,hMemory,hIndices,hReals,by omega⟩
  intro i hi
  apply Complex.ext
  · change final.memory (output+2*i)=s.memory (left+2*i)-s.memory (right+2*i)
    exact hWords (2*i) (by omega)
  · change final.memory (output+2*i+1)=s.memory (left+2*i+1)-s.memory (right+2*i+1)
    simpa only [Nat.add_assoc] using hWords (2*i+1) (by omega)

end NLAOrdinaryPolynomialDifferenceRow
