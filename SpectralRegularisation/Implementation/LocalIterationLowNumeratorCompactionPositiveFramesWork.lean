module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPositiveExecutionWork

@[expose] public section

/-! Exact physical frames for the complete actual positive scan branch.
The two rows and single real flag write are all inside the real arena. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionPositiveFrames
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCompactionPositiveExecution NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorCompactionSetup NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorGSSpans

theorem exact_frames {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) :
    (∀ a,(a < basisTarget original q ∨ basisTarget original q+2*original.indices 0 <= a) →
      (a < coefficientTarget original q ∨ coefficientTarget original q+2*original.indices 1 <= a) →
      a≠compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q →
      final.memory a=initial.memory a) ∧
    (∀ i,NLALocalIterationLowNumeratorCore.Outside i → final.indices i=initial.indices i) ∧
    (∀ i,9 <= i → final.registers i=initial.registers i) ∧
    final.memory (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q)=initial.registers 64 := by
  rcases h.stages with ⟨b,c,hB,hC,hM,hI,hR⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a haB haC haN
    exact (congrFun hM a).trans ((published_memory original q c a haN).trans
      ((hC.memory a haC).trans (hB.memory a haB)))
  · intro i hi
    have hNe : i≠119148 ∧ i≠119018:=by unfold NLALocalIterationLowNumeratorCore.Outside at hi;omega
    exact (congrFun hI i).trans ((published_index original q c i hNe.1 hNe.2).trans
      ((hC.indices i hi).trans (hB.indices i hi)))
  · intro i hi
    exact (congrFun hR i).trans ((hC.registers i hi).trans (hB.registers i hi))
  · exact (congrFun hM _).trans ((published_flag original q c).trans
      ((hC.registers 64 (by decide)).trans (hB.registers 64 (by decide))))

theorem source_prefix {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) :
    ∀ a,a < compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31) →
      final.memory a=initial.memory a := by
  intro a ha
  have ho:=NLALocalIterationLowNumeratorCompactionSpans.compact_order
    (original.indices 0) (original.indices 1) (original.indices 31)
  apply (exact_frames h).1 a
  · left
    dsimp [basisTarget]
    omega
  · left
    dsimp [coefficientTarget]
    omega
  · omega

theorem arena_frame {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hq : q < original.indices 1) :
    ∀ a,a < original.indices 31 ∨ factorEnd original <= a → final.memory a=initial.memory a := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  have hB : Within original (compactBasisStar d r F) (2*r*d):=
    NLALocalIterationLowNumeratorCompactionSpans.block_within original _ _
      (by simp [NLALocalIterationLowNumeratorCompactionSpans.blocks,d,r,F])
  have hC : Within original (compactCoefficients d r F) (2*r*r):=
    NLALocalIterationLowNumeratorCompactionSpans.block_within original _ _
      (by simp [NLALocalIterationLowNumeratorCompactionSpans.blocks,d,r,F])
  have hN : Within original (compactNorms d r F) r:=
    NLALocalIterationLowNumeratorCompactionSpans.block_within original _ _
      (by simp [NLALocalIterationLowNumeratorCompactionSpans.blocks,d,r,F])
  have hBR:=within_row hB hq
  have hCR:=within_row hC hq
  intro a ha
  exact (exact_frames h).1 a (outside_span hBR ha) (outside_span hCR ha) (outside_point hN ha hq)

end NLALocalIterationLowNumeratorCompactionPositiveFrames
end
