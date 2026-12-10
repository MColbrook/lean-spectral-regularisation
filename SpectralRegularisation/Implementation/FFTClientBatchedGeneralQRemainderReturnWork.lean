module

/- Attributed source port of BatchedGeneralQRemainderReturnWork; original pinned source SHA256 8bf393a86c04173b928b8853db167d53fc41e063af94bd3b5099a12325ebee88. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderSettingsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderAllocation NLAFFTClientBatchedGeneralQRemainderSettings

def returnAssignments : List Assignment :=
  [.add 15 30029 30099,.add 16 30029 30022,.add 0 30002 30099,.add 2 30010 30099]

theorem return_length : returnAssignments.length=4 := by decide

theorem return_values (L : Layout) (qbase : ℕ) (s : MachineState) (h : Cached L qbase s) :
    let t:=run returnAssignments s
    t.indices 0=L.rhs ∧ t.indices 2=count L ∧ t.indices 15=resultBase L qbase ∧
      t.indices 16=resultBase L qbase+2*(L.rhs*count L) := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.rhs_eq,h.count_eq,h.result_eq,
    h.words_eq,h.zero_eq]

theorem return_high (s : MachineState) (i : ℕ) (hi : 30200 ≤ i) :
    (run returnAssignments s).indices i=s.indices i :=
  settings_high _ (by simp [returnAssignments,destination]) s i (by omega)

end NLAFFTClientBatchedGeneralQRemainderReturn
