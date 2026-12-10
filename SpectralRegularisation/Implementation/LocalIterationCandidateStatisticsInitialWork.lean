module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsCacheWork

@[expose] public section

/-! Actual initial SSA equations create the immutable statistics cache
and transpose ABI. Closed program trees are not expanded in later proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsCache

theorem initial_cache (initial : MachineState) : Cache initial 0 (run initialAssignments initial) := by
  let ready:=run initialAssignments initial
  let n:=initial.indices 0
  let B:=initial.indices 31
  have hN : ready.indices 113600=n:=initial_copy initial 113600 0 (by simp [initialAssignments]) (by decide)
  have hOld : ready.indices 113601=initial.indices 1:=initial_copy initial 113601 1 (by simp [initialAssignments]) (by decide)
  have hB : ready.indices 113604=B:=initial_copy initial 113604 31 (by simp [initialAssignments]) (by decide)
  have hX : ready.indices 113610=initial.indices 15:=initial_copy initial 113610 15 (by simp [initialAssignments]) (by decide)
  have hY : ready.indices 113611=initial.indices 16:=initial_copy initial 113611 16 (by simp [initialAssignments]) (by decide)
  have hZero : ready.indices 113690=0:=initial_zero initial
  have hOne : ready.indices 113691=1:=initial_equations initial (.literal 113691 1) (by simp [initialAssignments])
  have hTwo : ready.indices 113692=2:=initial_equations initial (.literal 113692 2) (by simp [initialAssignments])
  have hNN : ready.indices 113693=n*n := by
    have h:=initial_equations initial (.mul 113693 113600 113600) (by simp [initialAssignments])
    change ready.indices 113693=ready.indices 113600*ready.indices 113600 at h
    rwa [hN] at h
  have hStep : ready.indices 113694=2*n := by
    have h:=initial_equations initial (.mul 113694 113600 113692) (by simp [initialAssignments])
    change ready.indices 113694=ready.indices 113600*ready.indices 113692 at h
    rw [hN,hTwo] at h
    exact h.trans (by ring)
  have hWords : ready.indices 113695=2*(n*n) := by
    have h:=initial_equations initial (.mul 113695 113693 113692) (by simp [initialAssignments])
    change ready.indices 113695=ready.indices 113693*ready.indices 113692 at h
    rw [hNN,hTwo] at h
    exact h.trans (by ring)
  have hXt : ready.indices 113612=transposeBase n B := by
    have h:=initial_equations initial (.add 113612 113604 113694) (by simp [initialAssignments])
    change ready.indices 113612=ready.indices 113604+ready.indices 113694 at h
    rwa [hB,hStep] at h
  have hAlpha : ready.indices 113613=alphaBase n B := by
    have h:=initial_equations initial (.add 113613 113612 113695) (by simp [initialAssignments])
    change ready.indices 113613=ready.indices 113612+ready.indices 113695 at h
    rwa [hXt,hWords] at h
  have hBeta : ready.indices 113614=betaBase n B := by
    have h:=initial_equations initial (.add 113614 113613 113694) (by simp [initialAssignments])
    change ready.indices 113614=ready.indices 113613+ready.indices 113694 at h
    rwa [hAlpha,hStep] at h
  have hPair : ready.indices 113615=pairingBase n B := by
    have h:=initial_equations initial (.add 113615 113614 113694) (by simp [initialAssignments])
    change ready.indices 113615=ready.indices 113614+ready.indices 113694 at h
    rwa [hBeta,hStep] at h
  have hEnd : ready.indices 113617=finalEnd n B := by
    have h:=initial_equations initial (.add 113617 113615 113694) (by simp [initialAssignments])
    change ready.indices 113617=ready.indices 113615+ready.indices 113694 at h
    rwa [hPair,hStep] at h
  have hCounter : ready.indices 113616=0:=initial_equations initial (.literal 113616 0) (by simp [initialAssignments])
  have hBits : ready.indices 113648=initial.indices 4500 := by
    have h:=initial_equations initial (.add 113648 4500 113690) (by simp [initialAssignments])
    change ready.indices 113648=ready.indices 4500+ready.indices 113690 at h
    have hf : ready.indices 4500=initial.indices 4500 := by
      apply run_index_outside
      simp [initialAssignments,destination]
    rwa [hf,hZero,Nat.add_zero] at h
  refine ⟨hN,hOld,hB,hX,hY,hXt,hAlpha,hBeta,hPair,hCounter,hEnd,hZero,hOne,hTwo,hBits,?_⟩
  intro i hLow hHigh
  apply initial_copy initial (113630+(i-18)) i
  · interval_cases i <;> simp [initialAssignments]
  · omega

theorem initial_transpose_inputs (initial : MachineState) :
    NLAOrdinaryRectangularTransposeData.Inputs (initial.indices 0) (initial.indices 0)
      (initial.indices 15) (transposeBase (initial.indices 0) (initial.indices 31))
      (run initialAssignments initial) := by
  let ready:=run initialAssignments initial
  have hc:=initial_cache initial
  constructor
  · have h:=initial_equations initial (.add 3200 113600 113690) (by simp [initialAssignments])
    change ready.indices 3200=ready.indices 113600+ready.indices 113690 at h
    rwa [hc.n,hc.zero,Nat.add_zero] at h
  · have h:=initial_equations initial (.add 3201 113600 113690) (by simp [initialAssignments])
    change ready.indices 3201=ready.indices 113600+ready.indices 113690 at h
    rwa [hc.n,hc.zero,Nat.add_zero] at h
  · have h:=initial_equations initial (.add 3202 113610 113690) (by simp [initialAssignments])
    change ready.indices 3202=ready.indices 113610+ready.indices 113690 at h
    rwa [hc.X,hc.zero,Nat.add_zero] at h
  · have h:=initial_equations initial (.add 3203 113612 113690) (by simp [initialAssignments])
    change ready.indices 3203=ready.indices 113612+ready.indices 113690 at h
    rwa [hc.transpose,hc.zero,Nat.add_zero] at h

end NLALocalIterationCandidateStatisticsInitial
end
