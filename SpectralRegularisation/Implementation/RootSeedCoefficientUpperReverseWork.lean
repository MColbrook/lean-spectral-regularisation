module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedKrylovMachine

structure ReverseData (initial f : MachineState) : Prop where
  cache : Cache initial f
  values : ∀ j, j ≤ initial.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) j=
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) (initial.indices 0-j)
  outside : SpanFrame initial f (initial.indices 16) (initial.indices 0+1)
  indices : ∀ i, 66400 ≤ i → f.indices i=initial.indices i
  reals : ∀ r, 10 ≤ r → f.registers r=initial.registers r

structure Data (initial f : MachineState) : Prop where
  cache : Cache initial f
  reverse_values : ∀ j, j ≤ initial.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) j=
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) (initial.indices 0-j)
  upper_values : ∀ row, row < initial.indices 0 → ∀ col, col < initial.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (initial.indices 0*row+col)=
      if row ≤ col then NLAPolynomialDegree.readComplex initial.memory (initial.indices 15)
        (initial.indices 0+row-col) else 0
  outside : ∀ addr, Outside initial addr → f.memory addr=initial.memory addr
  indices : ∀ i, 66400 ≤ i → f.indices i=initial.indices i
  reals : ∀ r, 10 ≤ r → f.registers r=initial.registers r

theorem reverse_phase (initial : MachineState)
    (hSep : initial.indices 15+2*(initial.indices 0+1) ≤ initial.indices 16) :
    ∃ r, execute NLAPolynomialReverseMachine.reverseProgram
      (11*(initial.indices 0+1)+7) {run captureAssignments initial with pc:=0}=some r ∧
      Halted NLAPolynomialReverseMachine.reverseProgram r ∧ ReverseData initial r := by
  have hv := capture_values initial
  obtain ⟨r,he,hh,hvals,hm,hf⟩ := NLARootSeedToeplitzMachine.reverse_kernel
    (initial.indices 0+1) (initial.indices 15) (initial.indices 16) hSep
    {run captureAssignments initial with pc:=0} rfl hv.2.1 hv.2.2.1 hv.2.2.2
  refine ⟨r,he,hh,?_⟩
  constructor
  · exact (hv.1.pc_transfer 0).preserved (fun i hi _ => hf.indices i (by omega))
  · intro j hj
    have hj' : j < initial.indices 0+1 := by omega
    have heq := hvals j hj'
    simpa only [Nat.add_sub_cancel_right,run_memory] using heq
  · intro addr ha
    exact (hm addr ha).trans (congrFun (run_memory captureAssignments initial) addr)
  · intro i hi
    exact (hf.indices i (by omega)).trans
      (setters_high captureAssignments (by simp) initial i hi)
  · intro r hr
    exact (hf.reals r hr).trans (congrFun (run_reals captureAssignments initial) r)

end NLARootSeedCoefficientUpperMachine
end
