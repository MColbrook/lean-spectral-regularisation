module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateRootWork

@[expose] public section

/-! Physical four-buffer views of the complete raw update certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateGeometry NLAIndividualComplexRankOneUpdateData

theorem Result.physical_matrices {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    readMatrix final.memory (final.indices 111010) (initial.indices 0)=inputOuter initial ∧
      readMatrix final.memory (final.indices 111011) (initial.indices 0)=Matrix.of (fun _ _=> -inputScalar initial) ∧
      readMatrix final.memory (final.indices 111012) (initial.indices 0)= (-inputScalar initial) • inputOuter initial ∧
      readMatrix final.memory (final.indices 111013) (initial.indices 0)=inputB initial+inputScalar initial • inputOuter initial := by
  obtain ⟨hP,hF,hS,hB,hEnd⟩:=pointers_as_bases h.persistent.parameters
  simpa only [hP,hF,hS,hB] using And.intro h.outer (And.intro h.constant (And.intro h.scaled h.matrix))

theorem Result.output_spans {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (slot : ℕ) (hSlot : slot∈[111010,111011,111012,111013]) :
    initial.indices 31 ≤ final.indices slot ∧
      final.indices slot+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31 := by
  have hm:=all_buffer_spans q R initial
  obtain ⟨hP,hF,hS,hB,hEnd⟩:=pointers_as_bases h.persistent.parameters
  rw [h.frontier,end_eq_final]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hSlot
  rcases hSlot with rfl|rfl|rfl|rfl
  · rw [hP]
    exact ⟨le_rfl,hm.1⟩
  · rw [hF]
    exact hm.2.1
  · rw [hS]
    exact hm.2.2.1
  · rw [hB]
    exact hm.2.2.2

theorem Result.pointer_values {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 111010=initial.indices 31 ∧
      final.indices 111011=initial.indices 31+4*(initial.indices 0*initial.indices 0)+2*initial.indices 0+
        NLARootOldPoleOuterLayout.paddingCost q R ∧
      final.indices 111012=final.indices 111011+2*(initial.indices 0*initial.indices 0) ∧
      final.indices 111013=final.indices 111012+2*(initial.indices 0*initial.indices 0) := by
  obtain ⟨hP,hF,hS,hB,hEnd⟩:=pointers_as_bases h.persistent.parameters
  refine ⟨hP,hF,?_,?_⟩
  · rw [hS,hF]
    rfl
  · rw [hB,hS]
    unfold outputBase scaledBase
    omega

theorem Result.frontier_bound {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 31 ≤ initial.indices 31+coefficient q R*(initial.indices 0+1)^2 := by
  rw [h.frontier]
  exact allocation_bound q R (initial.indices 0) (initial.indices 31)

theorem coefficient_positive (q R : ℕ) : 0 < coefficient q R := by
  unfold coefficient
  omega

end NLAIndividualComplexRankOneUpdate
end
