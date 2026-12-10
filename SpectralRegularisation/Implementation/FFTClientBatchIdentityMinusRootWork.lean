module

/- Attributed higher-client port of BatchIdentityMinusRootWork; original guarded source
SHA256 f2db656e484b1b75cfb1dfaf68cf7e3a70c4f76dd6ca41ce4f89783d3ce1bb53. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusRowsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData
open NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusInvariant NLAFFTClientBatchIdentityMinusRows

theorem batchProgram_correct (N k T A : ℕ) (s : MachineState) (hp : s.pc=0)
    (hN : s.indices 47800=N) (hk : s.indices 47801=k)
    (hT : s.indices 47802=T) (hA : s.indices 47803=A)
    (hSep : T+2*(N+1)*k*k≤A) :
    ∃ticks final, execute batchProgram ticks s=some final ∧
      ticks≤clock N k ∧ Halted batchProgram final ∧ final.pc=address 11 ∧
      final.indices 0=N ∧ final.indices 1=k ∧ final.indices 15=T ∧
      final.indices 16=A ∧ final.indices 17=A+2*N ∧ final.indices 18=A+2*N ∧
      (∀r, r < k → ∀c, c < k → ∀j, j < N →
        readComplex final.memory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k r c j)=
          (if r=c then 1 else 0)-
            readComplex s.memory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k r c j)) ∧
      (∀x,(x < T ∨ T+2*N*k*k≤x) ∧ (x < A ∨ A+2*N≤x) →
        final.memory x=s.memory x) ∧
      (∀i,47900≤ i → final.indices i=s.indices i) ∧
      (∀i,32≤ i → final.registers i=s.registers i) := by
  let start:=prepared 0 1 headerAssignments s
  have hStart : execute batchProgram 9 s=some start :=
    setup_execution 0 1 headerAssignments (by decide) rfl s (by simpa [address] using hp)
  have hcStart:=header_ready N k T A s hN hk hT hA
  have hvStart : Invariant s N k T A (0*k) start := by
    have h:=invariant_prepared s N k T A 0 0 1 s
      (invariant_initial N k T A s) headerAssignments (Or.inl rfl)
    simpa using h
  obtain ⟨tr,mid,he,hBound,hpc,hc,hv⟩:=rows_execute s N k T A hSep k 0 start
    (by omega) (prepared_pc 0 1 headerAssignments s) hcStart hvStart
  let final:=prepared 10 11 returnAssignments mid
  have hReturn : execute batchProgram 7 mid=some final :=
    setup_execution 10 11 returnAssignments (by decide) rfl mid hpc
  have hvFinal:=invariant_prepared s N k T A (k*k) 10 11 mid hv returnAssignments
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  refine ⟨9+(tr+7),final,?_,?_,program_halted final (prepared_pc 10 11 returnAssignments mid),
    prepared_pc 10 11 returnAssignments mid,?_,?_,?_,?_,?_,?_,?_,
    hvFinal.memory,hvFinal.indices,hvFinal.reals⟩
  · rw [execute_add,hStart,Option.bind_some,execute_add,he,Option.bind_some]
    exact hReturn
  · unfold clock
    omega
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.count_eq,hc.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.size_eq,hc.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.table_eq,hc.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.scratch_eq,hc.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.frontier_eq,hc.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hc.frontier_eq,hc.zero_eq]
  · intro r hr c hkc j hj
    have hRank : r*k+c < k*k := by nlinarith
    simpa [hRank] using hvFinal.words r hr c hkc j hj

end NLAFFTClientBatchIdentityMinusRoot
