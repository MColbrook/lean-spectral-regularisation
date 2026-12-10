module

public import SpectralRegularisation.Implementation.RootRescaledCopyWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree

/-- Copy and apply the dyadic scale already measured in register 171207.
The copy and coefficient-scaling kernels are reused from ComplexArrayCopyWork
and GeometricCoefficientScaleExecutionWork with common ratio one. -/
def bindRowScale : Program := [.indexLiteral 5 0 1,.indexAdd 15 16 5 2,
  .literal 8 0 3,.add 8 171207 8 4,.literal 9 1 5,.halt]
def rowScaleState (a : MachineState) : MachineState :=
  {a with
    pc:=5
    indices:=Function.update (Function.update a.indices 5 0) 15 (a.indices 16)
    registers:=Function.update (Function.update a.registers 8 (a.registers 171207)) 9 1}
def scaledNumeratorCopy : Program := sequenceProgram NLAComplexArrayCopy.copyProgram
  (sequenceProgram bindRowScale NLAGeometricCoefficientScaleMachine.scaleProgram)

theorem bind_row_scale (a : MachineState) (pc : a.pc=0) :
    execute bindRowScale 5 a=some (rowScaleState a) ∧ Halted bindRowScale (rowScaleState a) := by
  refine ⟨?_,rfl⟩
  simp [execute,step,bindRowScale,rowScaleState,pc,Function.update_apply]

theorem copy_numerator_row (a : MachineState) (pc : a.pc=0) (width src dst : ℕ)
    (len : a.indices 0=width) (input : a.indices 15=src) (output : a.indices 16=dst)
    (apart : src+2*width≤dst) :
    ∃ t f, execute scaledNumeratorCopy t a=some f ∧ Halted scaledNumeratorCopy f ∧ t≤23*width+29 ∧
      (∀ j, j<width → NLAPolynomialDegree.readComplex f.memory dst j=(a.registers 171207:ℂ)*NLAPolynomialDegree.readComplex a.memory src j) ∧
      (∀ z, z<dst ∨ dst+2*width≤z → f.memory z=a.memory z) ∧
      (∀ (i : ℕ), 33504 ≤ i → f.indices i=a.indices i) ∧ (∀ (i : ℕ), 10 ≤ i → f.registers i=a.registers i) := by
  obtain ⟨u,m,em,hm,_,price,dim,base,_,words,mem,ix,rr⟩ :=
    NLAComplexArrayCopy.copyProgram_correct width src dst (Or.inr apart) a pc len input output
  let s : MachineState := {m with pc:=0}
  have prep := bind_row_scale s rfl
  let c : MachineState := {rowScaleState s with pc:=0}
  have sz : c.indices 0=width := by simpa [c,s,rowScaleState] using dim
  have pos : c.indices 15=dst := by simpa [c,s,rowScaleState] using base
  have alph : c.registers 8=a.registers 171207 := by
    simpa [c,s,rowScaleState] using rr 171207 (by decide)
  obtain ⟨f,ef,hf,_,_,_,_,_,scaled,keep,ui,ur⟩ :=
    NLAGeometricCoefficientScaleExecution.scaleProgram_correct width dst (a.registers 171207) 1 c
      rfl sz pos alph (by simp [c,s,rowScaleState])
  have tail:=execute_sequence _ _ _ _ _ _ _ prep.1 prep.2 ef
  have stop:=halted_sequence bindRowScale _ _ hf
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ em hm tail,halted_sequence _ _ _ stop,by omega,?_,?_,?_,?_⟩
  · intro j hj
    have outputWord:=scaled j hj
    change NLAPolynomialDegree.readComplex f.memory dst j=NLAPolynomialDegree.readComplex m.memory dst j*(((a.registers 171207)*1^j:ℝ):ℂ) at outputWord
    change NLAPolynomialDegree.readComplex f.memory dst j=_
    rw [one_pow,mul_one,words j hj] at outputWord
    exact outputWord.trans (mul_comm _ _)
  · intro z hz; exact (keep z hz).trans (mem z hz)
  · intro i hi
    have p : c.indices i=m.indices i := by simp [c,s,rowScaleState,Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠15)]
    exact (ui i (by omega)).trans (p.trans (ix i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)))
  · intro i hi
    have p : c.registers i=m.registers i := by simp [c,s,rowScaleState,Function.update_of_ne (by omega : i≠8),Function.update_of_ne (by omega : i≠9)]
    exact (ur i (by omega)).trans (p.trans (rr i (by omega)))
end NLARootBatch.ReferenceTransport
end
