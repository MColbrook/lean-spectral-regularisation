module

public import SpectralRegularisation.Implementation.RootSeedKrylovValuesWork
public import SpectralRegularisation.Implementation.RootSeedStageCompositionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLARootSeedStages

def SpanFrame (s f : MachineState) (base count : ℕ) : Prop :=
  ∀a, (a < base ∨ base+2*count ≤ a) → f.memory a=s.memory a

structure KernelFrame (s f : MachineState) : Prop where
  indices : ∀i, 60000 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} := h.preserved (fun _ _ => rfl)

theorem Cache.kernel {initial s f : MachineState} (h : Cache initial s) (hf : KernelFrame s f) :
    Cache initial f := h.preserved (fun i hi => hf.indices i (by unfold cacheIndex at hi;omega))

theorem setters_counter (args : List NLANaturalIndexCode.Assignment)
    (hArgs : args ∈ [rowAssignments,productAssignments,downAssignments,transposeAssignments,restoreAssignments])
    (s : MachineState) : (NLANaturalIndexCode.run args s).indices 60006=s.indices 60006 := by
  apply NLANaturalIndexCode.run_index_outside
  have hx : ∀a ∈ args, NLANaturalIndexCode.destination a ≠ 60006 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl <;>
      simp [rowAssignments,productAssignments,downAssignments,transposeAssignments,
        restoreAssignments,NLANaturalIndexCode.destination]
  intro a ha heq
  exact hx a ha heq.symm

theorem span_read (s f : MachineState) (base count source sourceCount : ℕ) (hf : SpanFrame s f base count)
    (hsep : source+2*sourceCount ≤ base ∨ base+2*count ≤ source)
    (j : ℕ) (hj : j < sourceCount) :
    NLAPolynomialDegree.readComplex f.memory source j=
      NLAPolynomialDegree.readComplex s.memory source j := by
  have h0 : source+2*j < base ∨ base+2*count ≤ source+2*j := by omega
  have h1 : source+2*j+1 < base ∨ base+2*count ≤ source+2*j+1 := by omega
  simp only [NLAPolynomialDegree.readComplex,hf _ h0,hf _ h1]

theorem copy_kernel (N source target : ℕ)
    (hsep : target+2*N ≤ source ∨ source+2*N ≤ target)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=N)
    (hSource : s.indices 15=source) (hTarget : s.indices 16=target) :
    ∃t f, execute NLAComplexArrayCopy.copyProgram t s=some f ∧
      Halted NLAComplexArrayCopy.copyProgram f ∧ t ≤ 12*N+16 ∧
      (∀j < N, NLAPolynomialDegree.readComplex f.memory target j=
        NLAPolynomialDegree.readComplex s.memory source j) ∧
      SpanFrame s f target N ∧ KernelFrame s f := by
  obtain ⟨t,f,he,hh,hpcf,ht,h0,h16,h17,hw,hm,hi,hr⟩:=
    NLAComplexArrayCopy.copyProgram_correct N source target hsep s hpc hN hSource hTarget
  refine ⟨t,f,he,hh,ht,hw,hm,?_⟩
  constructor
  · intro i hi'
    exact hi i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  · intro r hr'
    exact hr r (by omega)

theorem product_kernel (N H X Y : ℕ)
    (hHY : H+2*N*N ≤ Y) (hXY : X+2*N ≤ Y)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 47000=N) (hOne : s.indices 47001=1)
    (hH : s.indices 47002=H) (hX : s.indices 47003=X) (hY : s.indices 47004=Y) :
    ∃f, execute NLAOrdinaryRectangularProductProgram.matrixProgram
        (NLAOrdinaryRectangularProductProgram.clock 1 N) s=some f ∧
      Halted NLAOrdinaryRectangularProductProgram.matrixProgram f ∧
      (∀row < N, NLAPolynomialDegree.readComplex f.memory Y row=
        NLAOrdinaryRectangularProductWords.entryValue s.memory 1 N H X row 0) ∧
      SpanFrame s f Y N ∧ KernelFrame s f := by
  obtain ⟨f,he,hh,hpcf,h0,h1,h15,h16,h17,hw,hm,hi,hr⟩:=
    NLAOrdinaryRectangularProductRoot.matrixProgram_correct 1 N H X Y s hpc
      hN hOne hH hX hY hHY (by simpa using hXY)
  refine ⟨f,he,hh,?_,?_,?_⟩
  · intro row hrow
    simpa using hw row hrow 0 (by omega)
  · simpa [SpanFrame] using hm
  · constructor
    · intro i hi'
      exact hi i (by omega)
    · intro r hr'
      exact hr r (by omega)

theorem transpose_kernel (N W K : ℕ) (hKW : K+2*N*N ≤ W)
    (s : MachineState) (hpc : s.pc=0)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs N N W K s) :
    ∃t f, execute NLAOrdinaryRectangularTransposeProgram.transposeProgram t s=some f ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram f ∧
      t ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock N N ∧
      (∀c < N, ∀i < N, NLAPolynomialDegree.readComplex f.memory K (N*c+i)=
        NLAPolynomialDegree.readComplex s.memory W (N*i+c)) ∧
      SpanFrame s f K (N*N) ∧ KernelFrame s f := by
  obtain ⟨t,f,he,hh,hpcf,ht,h0,h1,h16,h17,hw,hm,hi,hr⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct N N W K
      (Or.inl hKW) s hpc hInput
  refine ⟨t,f,he,hh,ht,?_,?_,?_⟩
  · simpa only [NLAToomStridedGather.complexWord,NLAPolynomialDegree.readComplex] using hw
  · simpa [SpanFrame,Nat.mul_assoc] using hm
  · constructor
    · intro i hi'
      exact hi i (by omega)
    · intro r hr'
      exact hr r (by omega)

end NLARootSeedKrylovMachine
end
