module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetCacheWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetStageMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationScalarCauchyJetProgram NLALocalIterationScalarCauchyJetCache
  NLALocalIterationScalarCauchyJetLayout

theorem denominator_values {n m poles left right q B : ℕ} {s : MachineState}
    (h : Cache n m poles left right q B s) (V D E : ℕ)
    (hCap : s.indices 112010=capacity n)
    (hQ : s.indices 112011=denominatorSource n B)
    (hV : s.indices 15=V) (hD : s.indices 16=D) (hE : s.indices 17=E) :
    Cache n m poles left right q B (run denominatorJetAssignments s) ∧
    (run denominatorJetAssignments s).indices 112020=V ∧
    (run denominatorJetAssignments s).indices 112021=D ∧
    (run denominatorJetAssignments s).indices 0=capacity n ∧
    (run denominatorJetAssignments s).indices 1=m ∧
    (run denominatorJetAssignments s).indices 15=denominatorSource n B ∧
    (run denominatorJetAssignments s).indices 16=q ∧
    (run denominatorJetAssignments s).indices 17=E := by
  constructor
  · exact h.after_setup _ (by simp [denominatorJetAssignments,destination,cacheAddresses])
  · simp [run,denominatorJetAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      hCap,hQ,hV,hD,hE,h.zero,h.queries,h.query]

theorem first_product_values {n m poles left right q B : ℕ} {s : MachineState}
    (h : Cache n m poles left right q B s) (NV ND QV QD E : ℕ)
    (hNV : s.indices 112020=NV) (hND : s.indices 112021=ND)
    (hQV : s.indices 15=QV) (hQD : s.indices 16=QD) (hE : s.indices 17=E) :
    Cache n m poles left right q B (run firstProductAssignments s) ∧
    (run firstProductAssignments s).indices 112020=NV ∧
    (run firstProductAssignments s).indices 112021=ND ∧
    (run firstProductAssignments s).indices 112022=QV ∧
    (run firstProductAssignments s).indices 112023=QD ∧
    (run firstProductAssignments s).indices 112024=E ∧
    (run firstProductAssignments s).indices 0=m ∧
    (run firstProductAssignments s).indices 15=ND ∧
    (run firstProductAssignments s).indices 16=QV ∧
    (run firstProductAssignments s).indices 17=E := by
  constructor
  · exact h.after_setup _ (by simp [firstProductAssignments,destination,cacheAddresses])
  · simp [run,firstProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      hNV,hND,hQV,hQD,hE,h.zero,h.queries]

end NLALocalIterationScalarCauchyJetStageMetadata
end
