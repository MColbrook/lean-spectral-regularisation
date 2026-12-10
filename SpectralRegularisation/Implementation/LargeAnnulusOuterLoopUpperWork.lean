module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterRoundUpperWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterLoopWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterRoundWork

@[expose] public section

/-! Finite induction for the actual outer controller. One retained label and
the produced halving bound rule out exhausting its computed budget. No future
query, filter trace, supplied successful state or unbounded history is a premise. -/
/-! Attribution: the frozen LargeAnnulusOuterLoopWork proof is reused below.
Only the stated upper-memory frame is strengthened; unchanged proof material
receives zero repeated credit. Original source SHA256 d7ac049d9b64a240c645f77d5f922831b280dbbc534f7204660233bd60bda767. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterLoopUpper
open Polynomial DeterministicSpectralRegularisation
  NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterFilterSuffix NLALargeAnnulusOuterBudget NLALargeAnnulusOuterRound

open NLALargeAnnulusOuterHeadUpper

theorem loop_correct {α : Type*} (radix m B polySource queryArena n : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : α → ℂ) (i : α) (z : ℂ)
    (hMatch : ‖values i-z‖ ≤ NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (hFixed : FixedCapture m p z) :
    ∀ remaining used (labels : List α) (initial : MachineState),
      0 < remaining → used+remaining=budget n → 2^used*labels.length ≤ n →
      i ∈ labels → (∀ j ∈ labels,‖values j‖ ≤ 2) → initial.pc=address radix 3 →
      Prepared m B polySource queryArena n remaining p values labels initial →
      ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
        ticks ≤ remaining*(roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B) ∧
        Halted (outerProgram radix) final ∧ final.pc=address radix 13 ∧
        Metadata m B polySource queryArena n final ∧
        Success radix m B polySource queryArena p final ∧
        (∀ x,x < initial.indices 30012 ∨ memoryEnd radix m B queryArena ≤ x → final.memory x=initial.memory x) ∧
        (∀ j,31000 ≤ j → final.indices j=initial.indices j) ∧
        (∀ j,4800 ≤ j → final.registers j=initial.registers j) := by
  intro remaining
  induction remaining with
  | zero =>
    intro used labels initial hPos
    omega
  | succ remaining ih =>
    intro used labels initial hPos hUsed hSize hi hNorm hpc hPrepared
    obtain ⟨roundTicks,mid,hRound,hRoundClock,hMetaMid,hOutcome,hRoundMem,hRoundIndex,hRoundReals⟩:=
      NLALargeAnnulusOuterRoundUpper.round_correct radix m B polySource queryArena n (remaining+1) hRadix hm (by omega)
        p hMonic hDegree hUnit values labels i hi z hMatch hFixed hNorm initial hpc hPrepared
    rcases hOutcome with ⟨hSuccess,hSuccessPc⟩|hNext
    · have hClock : roundTicks ≤ (remaining+1)*(roundOverhead n+
          NLALargeAnnulusChainExecution.chainClock radix m B) := by
        calc
          roundTicks ≤ roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B := hRoundClock
          _ ≤ (remaining+1)*(roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B) := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right
              (roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B)
              (show 1 ≤ remaining+1 by omega)
      exact ⟨roundTicks,mid,hRound,hClock,program_halted radix mid hSuccessPc,hSuccessPc,
        hMetaMid,hSuccess,hRoundMem,hRoundIndex,hRoundReals⟩
    · obtain ⟨kept,hKeep,hKeepPos,hHalf,hSubset,hPreparedNext,hNextPc,hFront⟩:=hNext
      have hSizeNext : 2^(used+1)*kept.length ≤ n := size_bound_step n used labels.length kept.length hSize hHalf
      have hUsedNext : used+1+remaining=budget n := by omega
      have hRemainingPos : 0 < remaining := by
        by_contra h
        have hZero : remaining=0 := by omega
        exact retained_label_prevents_exhaustion n (used+1) kept.length
          (by omega) hKeepPos hSizeNext
      have hPreparedRemaining : Prepared m B polySource queryArena n remaining p values kept mid := by
        simpa only [Nat.add_sub_cancel] using hPreparedNext
      have hMidPc : mid.pc=address radix 3 := by
        have hNe : remaining≠0 := by omega
        simpa only [Nat.add_sub_cancel,if_neg hNe] using hNextPc
      have hNormNext : ∀ j ∈ kept,‖values j‖ ≤ 2 := fun j hj => hNorm j (hSubset hj)
      obtain ⟨restTicks,final,hRest,hRestClock,hHalt,hFinalPc,hMetaFinal,hSuccess,
        hRestMem,hRestIndex,hRestReals⟩:=
        ih (used+1) kept mid hRemainingPos hUsedNext hSizeNext hKeep hNormNext hMidPc hPreparedRemaining
      have hAll : execute (outerProgram radix) (roundTicks+restTicks) initial=some final := by
        rw [execute_add,hRound,Option.bind_some]
        exact hRest
      have hClock : roundTicks+restTicks ≤ (remaining+1)*(roundOverhead n+
          NLALargeAnnulusChainExecution.chainClock radix m B) := by
        calc
          roundTicks+restTicks ≤ (roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B)+
              remaining*(roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B) :=
            Nat.add_le_add hRoundClock hRestClock
          _=(remaining+1)*(roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B) := by ring
      refine ⟨roundTicks+restTicks,final,hAll,hClock,hHalt,hFinalPc,hMetaFinal,hSuccess,?_,?_,?_⟩
      · intro x hx
        have hXmid : x < mid.indices 30012 ∨ memoryEnd radix m B queryArena ≤ x := by
          rcases hx with hx|hx
          · exact Or.inl (by rw [hFront];omega)
          · exact Or.inr hx
        exact (hRestMem x hXmid).trans (hRoundMem x hx)
      · intro j hj
        exact (hRestIndex j hj).trans (hRoundIndex j hj)
      · intro j hj
        exact (hRestReals j hj).trans (hRoundReals j hj)

end NLALargeAnnulusOuterLoopUpper
end
