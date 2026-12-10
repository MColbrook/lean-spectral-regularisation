module

public import SpectralRegularisation.Implementation.LocalIterationCharpolyRootCacheWork
public import SpectralRegularisation.Implementation.LocalIterationImplicitReferenceDataWork

@[expose] public section

/-! First actual four stages. Charpoly coefficients are computed from the
stored low-rank representation and identified with the logical matrix X*(diag(lambda)+R*K*L)*W.
The normalized-root input and all its cache facts are constructed here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationImplicitRootReady
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALocalIterationImplicitReference NLALocalIterationCharpolyRootProgram
  NLALocalIterationCharpolyRootCache
open NLAFFTClientReferenceCauchyPencilCharpolyValues
  NLAFFTClientReferenceCauchyPencilInterpolationData NLAReferenceCauchyPencilLayout

def prefixSources : List Program := [
  saveRealProgram,program saveAssignments,
  NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram 32,
  program rootSetupAssignments]

structure Ready (initial current : MachineState) : Prop where
  cache : Cache initial current
  dimension : current.indices 0=order initial
  precision : current.indices 4500=bits initial
  coefficient_pointer : current.indices 96080=frontier initial
  coefficient_end : current.indices 96082=frontier initial+2*(order initial+1)
  input_pointer : current.indices 26=frontier initial
  frontier : current.indices 31=frontier initial+2*(order initial+1)
  coefficients : ∀ j,j < order initial+1 →
    readComplex current.memory (current.indices 26) j=(currentMatrix initial).charpoly.coeff j
  memory_prefix : ∀ x,x < NLALocalIterationImplicitReference.frontier initial → current.memory x=initial.memory x
  index_frame : ∀ i,49200 ≤ i → (i < 96000 ∨ 96100 ≤ i) → current.indices i=initial.indices i
  real_frame : ∀ i,32 ≤ i → i ≠ 97089 → current.registers i=initial.registers i
  saved_delta : current.registers 97089=initial.registers 89

theorem prepare (initial : MachineState) (hStored : StoredReference initial) :
    ∃ tc ready,ChainExecution prefixSources initial (tc+39) ready ∧ Ready initial ready ∧
      (tc:ℝ) ≤ (NLAFFTClientReferencePencilLog.interpolationBound (order initial) (width initial):ℝ) := by
  let a:=savedReal {initial with pc:=0}
  obtain ⟨heA,hhA⟩:=saveReal_correct {initial with pc:=0} rfl
  let b:=run saveAssignments {a with pc:=0}
  obtain ⟨heB,hhB,hpB⟩:=program_correct saveAssignments {a with pc:=0} rfl
  have cb : Cache initial b :=
    (save_cache {a with pc:=0}).input_transfer initial rfl
  have hmB : b.memory=initial.memory := run_memory saveAssignments {a with pc:=0}
  obtain ⟨hABI0,hABI1,hABI2,hABI3,hABI4,hABI5,hABI6⟩:=save_abi {a with pc:=0}
  obtain ⟨tc,c,hC,hCoeffs,hClock⟩:=
    NLAFFTClientReferenceCauchyPencilCharpolyLog.charpolyProgram_with_rate
      32 (order initial) (width initial) (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) (frontier initial) (by decide)
      {b with pc:=0} rfl hABI0 hABI1 hABI2 hABI3 hABI4 hABI5 hABI6
      hStored.nodes_before hStored.core_before hStored.left_before hStored.right_before
      (by intro i hi; change ‖readComplex b.memory _ i‖ ≤ 2; rw [hmB]; exact hStored.reference_norm ⟨i,hi⟩)
  have cc : Cache initial c := cb.transfer (by
    intro i hi
    exact hC.indices i (by have:=hi.1;omega))
  let d:=run rootSetupAssignments {c with pc:=0}
  obtain ⟨heD,hhD,hpD⟩:=program_correct rootSetupAssignments {c with pc:=0} rfl
  have cc0 : Cache initial {c with pc:=0} := cc.pc_transfer initial.pc 0
  have cd : Cache initial d := rootSetup_cache cc0
  obtain ⟨hD80,hD82,hD0,hD26,hD31,hD45⟩:=rootSetup_values cc0
  have hmD : d.memory=c.memory := run_memory rootSetupAssignments {c with pc:=0}
  have hWordsC (j : ℕ) (hj : j < order initial+1) :
      readComplex c.memory (frontier initial) j=(currentMatrix initial).charpoly.coeff j := by
    have h:=hCoeffs j hj
    change readComplex c.memory _ j=
      (representedMatrix (order initial) (width initial) (initial.indices 15) (initial.indices 16)
        (initial.indices 17) (initial.indices 18) b.memory).charpoly.coeff j at h
    rw [hmB] at h
    change readComplex c.memory _ j=(coordinateMatrix initial).charpoly.coeff j at h
    rw [coordinate_charpoly hStored] at h
    exact h
  have hTrace : ChainExecution prefixSources initial (1+1+(28+1+(tc+1+(6+1+0)))) d :=
    ChainExecution.cons _ _ _ _ _ _ _ heA hhA
      (ChainExecution.cons _ _ _ _ _ _ _ heB hhB
      (ChainExecution.cons _ _ _ _ _ _ _ hC.execution hC.halted
      (ChainExecution.cons _ _ _ _ _ _ _ heD hhD (ChainExecution.nil d))))
  have hTicks : 1+1+(28+1+(tc+1+(6+1+0)))=tc+39 := by omega
  rw [hTicks] at hTrace
  refine ⟨tc,d,hTrace,?_,hClock⟩
  refine ⟨cd,hD0,hD45,hD80.trans hC.output,?_,hD26.trans hC.output,?_,?_,?_,?_,?_,?_⟩
  · simpa only [liveEnd,samples] using hD82.trans hC.outputEnd
  · simpa only [liveEnd,samples] using hD31.trans hC.outputEnd
  · intro j hj
    rw [hD26,hC.output,hmD]
    exact hWordsC j hj
  · intro x hx
    rw [hmD]
    exact (hC.memory x (Or.inl hx)).trans (congrFun hmB x)
  · intro i hi hout
    exact (rootSetup_high_frame {c with pc:=0} i hi (by omega) (by omega)).trans
      ((hC.indices i hi).trans (save_high_frame {a with pc:=0} i hi hout))
  · intro i hi hnot
    refine (congrFun (run_reals rootSetupAssignments {c with pc:=0}) i).trans ((hC.reals i hi).trans ?_)
    have hSave: b.registers i=a.registers i:=congrFun (run_reals saveAssignments {a with pc:=0}) i
    refine hSave.trans ?_
    simp only [a,savedReal,Function.update_of_ne hnot]
  · rw [congrFun (run_reals rootSetupAssignments {c with pc:=0}) 97089,
      hC.reals 97089 (by decide)]
    change b.registers 97089=initial.registers 89
    rw [congrFun (run_reals saveAssignments {a with pc:=0}) 97089]
    simp only [a,savedReal,Function.update_self]

end NLALocalIterationImplicitRootReady
end

