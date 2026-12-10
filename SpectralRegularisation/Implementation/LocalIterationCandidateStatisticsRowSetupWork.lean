module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsCacheWork

@[expose] public section

/-! Actual eight-instruction argument setters for the two strided sums
and ordinary one-by-n by n-by-one product. All cache fields survive. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsRowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsCache

theorem alpha_values {n Xt Y alpha beta pair j : ℕ} {t : MachineState}
    (h : RowInputs n Xt Y alpha beta pair j t) :
    RowInputs n Xt Y alpha beta pair j (run alphaAssignments t) ∧
      NLAVectorSquaredSumData.Inputs n (Xt+2*n*j) 1 (run alphaAssignments t) ∧
      (run alphaAssignments t).indices 113660=alpha+2*j ∧
      (run alphaAssignments t).indices 113662=Xt+2*n*j := by
  refine ⟨NLALocalIterationCandidateStatisticsCache.RowInputs.transfer h
    (assignment_protected alphaAssignments (Or.inl rfl) t),?_,?_,?_⟩
  · constructor <;> simp [alphaAssignments,run,applyAssignment,destination,
      NLANaturalIndexCode.value,h.n,h.transpose,h.alpha,h.counter,h.zero,h.one,h.two,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  · simp [alphaAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
      h.alpha,h.counter,h.zero,h.two,Nat.mul_comm]
  · simp [alphaAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
      h.n,h.transpose,h.counter,h.zero,h.two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem beta_values {n Xt Y alpha beta pair j : ℕ} {t : MachineState}
    (h : RowInputs n Xt Y alpha beta pair j t) :
    RowInputs n Xt Y alpha beta pair j (run betaAssignments t) ∧
      NLAVectorSquaredSumData.Inputs n (Y+2*n*j) 1 (run betaAssignments t) ∧
      (run betaAssignments t).indices 113660=beta+2*j ∧
      (run betaAssignments t).indices 113663=Y+2*n*j := by
  refine ⟨NLALocalIterationCandidateStatisticsCache.RowInputs.transfer h
    (assignment_protected betaAssignments (Or.inr (Or.inl rfl)) t),?_,?_,?_⟩
  · constructor <;> simp [betaAssignments,run,applyAssignment,destination,
      NLANaturalIndexCode.value,h.n,h.Y,h.beta,h.counter,h.zero,h.one,h.two,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  · simp [betaAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
      h.beta,h.counter,h.zero,h.two,Nat.mul_comm]
  · simp [betaAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
      h.n,h.Y,h.counter,h.zero,h.two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem beta_keeps_Xrow (t : MachineState) :
    (run betaAssignments t).indices 113662=t.indices 113662 := by
  apply run_index_outside
  simp [betaAssignments,destination]

theorem pair_values {n Xt Y alpha beta pair j : ℕ} {t : MachineState}
    (h : RowInputs n Xt Y alpha beta pair j t)
    (hX : t.indices 113662=Xt+2*n*j) (hY : t.indices 113663=Y+2*n*j) :
    RowInputs n Xt Y alpha beta pair j (run pairAssignments t) ∧
      (run pairAssignments t).indices 47014=1 ∧
      (run pairAssignments t).indices 47000=n ∧
      (run pairAssignments t).indices 47001=1 ∧
      (run pairAssignments t).indices 47002=Y+2*n*j ∧
      (run pairAssignments t).indices 47003=Xt+2*n*j ∧
      (run pairAssignments t).indices 47004=pair+2*j := by
  refine ⟨NLALocalIterationCandidateStatisticsCache.RowInputs.transfer h
    (assignment_protected pairAssignments (Or.inr (Or.inr rfl)) t),?_⟩
  simp [pairAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
    h.n,h.pairing,h.counter,h.zero,h.two,hX,hY,Nat.mul_comm]

end NLALocalIterationCandidateStatisticsRowSetup
end
