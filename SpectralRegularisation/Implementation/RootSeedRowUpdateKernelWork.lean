module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixMeaningWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork
public import SpectralRegularisation.Implementation.RealWordAddWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovMachine

theorem difference_kernel (N left right target : ℕ)
    (hLeft : left+2*N ≤ target) (hRight : right+2*N ≤ target)
    (s : MachineState) (hp : s.pc=0) (hN : s.indices 0=2*N)
    (hL : s.indices 15=left) (hR : s.indices 16=right) (hT : s.indices 17=target) :
    ∃ ticks f, execute NLARealWordSubtract.subtractProgram ticks s=some f ∧
      Halted NLARealWordSubtract.subtractProgram f ∧ ticks ≤ 18*N+7 ∧
      (∀ j < N, readComplex f.memory target j=
        readComplex s.memory left j-readComplex s.memory right j) ∧
      SpanFrame s f target N ∧ KernelFrame s f := by
  obtain ⟨ticks,f,he,hh,hpc,ht,hw,hm,hc,hi,hr⟩ :=
    NLARealWordSubtract.subtractProgram_correct (2*N) left right target s hp hN hL hR hT
      (Or.inr hLeft) (Or.inr hRight)
  refine ⟨ticks,f,he,hh,by omega,?_,hm,⟨fun i hik => hi i (by omega),
    fun r hrk => hr r (by omega)⟩⟩
  intro j hj
  apply Complex.ext
  · change f.memory (target+2*j)=s.memory (left+2*j)-s.memory (right+2*j)
    exact hw (2*j) (by omega)
  · change f.memory (target+2*j+1)=s.memory (left+2*j+1)-s.memory (right+2*j+1)
    simpa only [Nat.add_assoc] using hw (2*j+1) (by omega)

theorem addition_kernel (N left right target : ℕ)
    (hLeft : left+2*N ≤ target) (hRight : right+2*N ≤ target)
    (s : MachineState) (hp : s.pc=0) (hN : s.indices 0=2*N)
    (hL : s.indices 15=left) (hR : s.indices 16=right) (hT : s.indices 17=target) :
    ∃ ticks f, execute NLARealWordAdd.addProgram ticks s=some f ∧
      Halted NLARealWordAdd.addProgram f ∧ ticks ≤ 18*N+7 ∧
      (∀ j < N, readComplex f.memory target j=
        readComplex s.memory left j+readComplex s.memory right j) ∧
      SpanFrame s f target N ∧ KernelFrame s f := by
  obtain ⟨ticks,f,he,hh,hpc,ht,hw,hm,hc,hi,hr⟩ :=
    NLARealWordAdd.addProgram_correct (2*N) left right target s hp hN hL hR hT
      (Or.inr hLeft) (Or.inr hRight)
  refine ⟨ticks,f,he,hh,by omega,?_,hm,⟨fun i hik => hi i (by omega),
    fun r hrk => hr r (by omega)⟩⟩
  intro j hj
  apply Complex.ext
  · change f.memory (target+2*j)=s.memory (left+2*j)+s.memory (right+2*j)
    exact hw (2*j) (by omega)
  · change f.memory (target+2*j+1)=s.memory (left+2*j+1)+s.memory (right+2*j+1)
    simpa only [Nat.add_assoc] using hw (2*j+1) (by omega)

theorem transpose_kernel (N source target : ℕ) (hSep : source+2*N*(N+1) ≤ target)
    (s : MachineState) (hp : s.pc=0)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs N N source target s) :
    ∃ ticks f, execute NLAOrdinaryRectangularTransposeProgram.transposeProgram ticks s=some f ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram f ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock N N ∧
      (∀ col < N, ∀ row < N, readComplex f.memory target (N*col+row)=
        readComplex s.memory source (N*row+col)) ∧
      SpanFrame s f target (N*N) ∧ KernelFrame s f := by
  obtain ⟨ticks,f,he,hh,hpc,ht,h0,h1,h16,h17,hw,hm,hi,hr⟩ :=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct N N source target
      (Or.inr hSep) s hp hInput
  refine ⟨ticks,f,he,hh,ht,?_,?_,?_,?_⟩
  · simpa only [NLAToomStridedGather.complexWord,readComplex] using hw
  · simpa only [SpanFrame,Nat.mul_assoc] using hm
  · intro i hik
    exact hi i (by omega)
  · intro r hrk
    exact hr r (by omega)

end NLARootSeedRowUpdateMachine
end
