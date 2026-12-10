module

public import SpectralRegularisation.Implementation.SourceWordNegationWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork

@[expose] public section

/-! Actual constant and negative thin generators. One complex vector of ones
serves as n×1 and 1×n, with the same two-word layout. Negation operates on
both real and imaginary words of every stored rectangular entry. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryInputs
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData
  NLAStructuredCorrection

theorem ones_stage (n dest : ℕ) (a : MachineState) (pc : a.pc=0)
    (hN : a.indices 0=n) (hd : a.indices 16=dest)
    (one : (⟨a.registers 8,a.registers 9⟩:ℂ)=1) :
    ∃ f,execute NLAComplexConstantFill.fillProgram (6*n+4) a=some f ∧
      Halted NLAComplexConstantFill.fillProgram f ∧
      rawMatrix f.memory dest n 1=onesColumn n ∧ rawMatrix f.memory dest 1 n=onesRow n ∧
      (∀ x,x<dest ∨ dest+2*n ≤ x → f.memory x=a.memory x) ∧
      (∀ i,4 ≤ i → f.indices i=a.indices i) ∧ f.registers=a.registers := by
  obtain ⟨f,ex,hh,_,hw,hm,hi,hr,_⟩:=NLAComplexConstantFill.fillProgram_correct n dest 1 a pc hN hd one
  refine ⟨f,ex,hh,?_,?_,hm,hi,hr⟩
  · apply Matrix.ext
    intro i j
    have hj : j.val=0 := by have:=j.isLt;omega
    simpa [rawMatrix,onesColumn,hj] using hw i.val i.isLt
  · apply Matrix.ext
    intro i j
    have hi0 : i.val=0 := by have:=i.isLt;omega
    simpa [rawMatrix,onesRow,hi0] using hw j.val j.isLt

theorem negative_stage (n r source dest : ℕ) (a : MachineState) (pc : a.pc=0)
    (cnt : a.indices 0=2*(n*r)) (src : a.indices 15=source) (dst : a.indices 17=dest)
    (below : source+2*(n*r) ≤ dest) :
    ∃ ticks f,execute NLASourceWordNegation.negateProgram ticks a=some f ∧
      Halted NLASourceWordNegation.negateProgram f ∧ ticks ≤ 7*(2*(n*r))+7 ∧
      rawMatrix f.memory dest n r= -rawMatrix a.memory source n r ∧
      (∀ x,x<dest ∨ dest+2*(n*r) ≤ x → f.memory x=a.memory x) ∧
      (∀ i,7 ≤ i → f.indices i=a.indices i) ∧
      (∀ i,3 ≤ i → f.registers i=a.registers i) := by
  obtain ⟨ticks,f,he,hh,_,ht,hw,hm,_,hi,hr⟩:=NLASourceWordNegation.negateProgram_correct
    (2*(n*r)) source dest a pc cnt src dst (Or.inr below)
  refine ⟨ticks,f,he,hh,ht,?_,hm,hi,hr⟩
  apply Matrix.ext
  intro i j
  have hidx:=NLAFFTClientStoredCandidatePrefix.row_index_lt n r i.val j.val i.isLt j.isLt
  apply Complex.ext
  · exact hw (2*(i.val*r+j.val)) (by omega)
  · change f.memory (dest+2*(i.val*r+j.val)+1)= -a.memory (source+2*(i.val*r+j.val)+1)
    simpa only [Nat.add_assoc] using hw (2*(i.val*r+j.val)+1) (by omega)

end NLARootGeneralAuxiliaryInputs
end
