module

/- Attributed higher-client port of OrdinaryRectangularProductRootWork; original guarded
source SHA256 a47ed5972e5924c1862abedaf8d0f38a05d9130b4b646d2f9d96659b2e276055. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductRowsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAFFTClientOrdinaryRectangularProductProgram NLAFFTClientOrdinaryRectangularProductCalls
open NLAFFTClientOrdinaryRectangularProductData NLAFFTClientOrdinaryRectangularProductMetadata
open NLAOrdinaryRectangularProductWords NLAFFTClientOrdinaryRectangularProductInvariant
open NLAFFTClientOrdinaryRectangularProductRows

theorem matrixProgram_correct (n k K L B : ℕ) (s : MachineState) (hp : s.pc=0)
    (hk : s.indices 47000=k) (hn : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B)
    (hKs : K+2*k*k≤B) (hLs : L+2*k*n≤B) :
    ∃final, execute matrixProgram (clock n k) s=some final ∧
      Halted matrixProgram final ∧ final.pc=address 9 ∧
      final.indices 0=k ∧ final.indices 1=n ∧ final.indices 15=B ∧
      final.indices 16=B+2*k*n ∧ final.indices 17=B+2*k*n ∧
      (∀row, row < k → ∀col, col < n →
        readComplex final.memory B (row*n+col)=entryValue s.memory n k K L row col) ∧
      (∀x, x < B ∨ B+2*k*n≤x → final.memory x=s.memory x) ∧
      (∀r,47200≤r → final.indices r=s.indices r) ∧
      (∀r,8≤r → final.registers r=s.registers r) := by
  let start:=prepared 0 1 headerAssignments s
  have hStart : execute matrixProgram 12 s=some start := by
    exact setup_execution 0 1 headerAssignments (by decide) rfl s (by simpa [address] using hp)
  have hcStart:=header_ready n k K L B s hk hn hK hL hB
  have haStart : Accumulated s n k K L B (0*n) start := by
    have h:=accumulated_prepared s n k K L B 0 0 1 s
      (accumulated_initial n k K L B s) headerAssignments (Or.inl rfl)
    simpa using h
  obtain ⟨mid,he,hpMid,hcMid,haMid⟩:=rows_execute s n k K L B hKs hLs k 0 start
    (by omega) (prepared_pc 0 1 headerAssignments s) hcStart haStart
  let final:=prepared 8 9 returnAssignments mid
  have hReturn : execute matrixProgram 6 mid=some final :=
    setup_execution 8 9 returnAssignments (by decide) rfl mid hpMid
  have haFinal : Accumulated s n k K L B (k*n) final :=
    accumulated_prepared s n k K L B _ 8 9 mid haMid returnAssignments
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨final,?_,program_halted final (prepared_pc 8 9 returnAssignments mid),
    prepared_pc 8 9 returnAssignments mid,?_,?_,?_,?_,?_,?_,?_,
    haFinal.indices_high,haFinal.registers_high⟩
  · rw [clock,show 19+k*(n*(18*k+24)+8)=
        12+(k*(n*(18*k+24)+8)+1+6) by ring,
      execute_add,hStart,Option.bind_some,execute_add,he,Option.bind_some]
    exact hReturn
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hcMid.k_eq,hcMid.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hcMid.n_eq,hcMid.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hcMid.B_eq,hcMid.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hcMid.end_eq,hcMid.zero_eq]
  · simp [final,prepared_index,returnAssignments,run,applyAssignment,value,destination,
      hcMid.end_eq,hcMid.zero_eq]
  · intro row hr col hc
    exact haFinal.entries row hr col hc (by nlinarith)
  · intro x hx
    exact haFinal.memory_frame x (by simpa [Nat.mul_assoc] using hx)

end NLAFFTClientOrdinaryRectangularProductRoot
