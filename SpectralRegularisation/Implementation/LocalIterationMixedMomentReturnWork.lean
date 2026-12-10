module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentPrefixWork

@[expose] public section

/-! Actual return setters restore original n/m, precision and metadata
and publish the exact real quadratic forms and retained input pointers. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData
open NLALocalIterationMixedMomentCache

theorem return_correct (initial s : MachineState) (hc : Cache initial (initial.indices 0) s)
    (hp : Prefix initial (initial.indices 0) s) :
    ∃ final,execute (NLANaturalIndexCode.program returnAssignments) 22 {s with pc:=0}=some final ∧
      Halted (NLANaturalIndexCode.program returnAssignments) final ∧ Result initial final := by
  let final:=run returnAssignments {s with pc:=0}
  obtain ⟨he,hh,_⟩:=program_correct returnAssignments {s with pc:=0} rfl
  have hc0 : Cache initial (initial.indices 0) {s with pc:=0}:=by exact {hc with}
  obtain ⟨hN,hM,hO,hE,hBits⟩:=return_values hc0
  change final.indices 31=finalEnd (initial.indices 0) (initial.indices 1) (initial.indices 31) at hE
  have hm : final.memory=s.memory:=run_memory _ _
  have hHigh (i : ℕ) (hi : 47200 ≤ i) : final.indices i=s.indices i := by
    apply run_index_outside
    simp [returnAssignments,destination]
    omega
  refine ⟨final,he,hh,hN,hM,hBits,hO,(hHigh _ (by decide)).trans hc.coefficients,
    (hHigh _ (by decide)).trans hc.moments,hE,?_,return_metadata hc0,?_,?_,?_⟩
  · intro t
    rw [hO,hm]
    exact hp.values t t.isLt
  · intro i hi ho
    exact (hHigh i hi).trans (hp.indices i hi ho)
  · intro i hi
    exact (congrFun (run_reals returnAssignments {s with pc:=0}) i).trans (hp.registers i hi)
  · intro a ha
    rw [hm]
    rw [hE] at ha
    exact hp.memory a ha

end NLALocalIterationMixedMomentReturn
end
