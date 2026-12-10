module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterHeadWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterFilterSuffixWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterBudgetWork

@[expose] public section

/-! A full actual outer round. The preserved candidate is one fixed occurrence
label, including repeated values. A filtering branch returns the exact next
ordinary word array and finite-counter invariant, not a future-trace promise. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterRound
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterFilterSuffix NLALargeAnnulusOuterBudget

def Prepared {α : Type*} (m B polySource queryArena n remaining : ℕ) (p : ℂ[X])
    (values : α → ℂ) (labels : List α) (s : MachineState) : Prop :=
  Metadata m B polySource queryArena n s ∧ s.indices 30010=labels.length ∧
    s.indices 30014=remaining ∧ labels.length ≤ n ∧
    ReadsComplex s.memory (s.indices 30011) (labels.map values) ∧
    s.indices 30011+2*labels.length ≤ s.indices 30012 ∧
    polySource+2*(m+1) ≤ s.indices 30012 ∧
    s.indices 30012+4*n*remaining ≤ queryArena ∧
    (∀ i < m+1,readComplex s.memory polySource i=p.coeff i) ∧
    s.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ))

def Success (radix m B polySource queryArena : ℕ) (p : ℂ[X]) (s : MachineState) : Prop :=
  ∃ lastInput : MachineState,NLALargeAnnulusIteration.Success radix m B polySource queryArena p lastInput s

def Next {α : Type*} (radix m B polySource queryArena n remaining : ℕ) (p : ℂ[X])
    (values : α → ℂ) (labels : List α) (i : α) (initial final : MachineState) : Prop :=
  ∃ kept : List α,i ∈ kept ∧ 0 < kept.length ∧ kept.length ≤ labels.length/2 ∧
    kept ⊆ labels ∧ Prepared m B polySource queryArena n (remaining-1) p values kept final ∧
    final.pc=(if remaining-1=0 then address radix 13 else address radix 3) ∧
    final.indices 30012=initial.indices 30012+4*labels.length

theorem round_correct {α : Type*} (radix m B polySource queryArena n remaining : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (hRemaining : 0 < remaining)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (values : α → ℂ) (labels : List α)
    (i : α) (hi : i ∈ labels) (z : ℂ)
    (hMatch : ‖values i-z‖ ≤ NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (hFixed : FixedCapture m p z) (hNorm : ∀ j ∈ labels,‖values j‖ ≤ 2)
    (initial : MachineState) (hpc : initial.pc=address radix 3)
    (hPrepared : Prepared m B polySource queryArena n remaining p values labels initial) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      ticks ≤ roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B ∧
      Metadata m B polySource queryArena n final ∧
      ((Success radix m B polySource queryArena p final ∧ final.pc=address radix 13) ∨
        Next radix m B polySource queryArena n remaining p values labels i initial final) ∧
      (∀ x,x < initial.indices 30012 → final.memory x=initial.memory x) ∧
      (∀ j,31000 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,4800 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨hMeta,hCount,hCounter,hSize,hRead,hFresh,hPolyBefore,hReserve,hWords,hA⟩:=hPrepared
  have hPos : 0 < (labels.map values).length := by
    simpa only [List.length_map] using List.length_pos_of_mem hi
  have hValuesNorm : ∀ v ∈ labels.map values,‖v‖ ≤ 2 := by
    intro v hv
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
    exact hNorm j hj
  have hQueryBefore : initial.indices 30012+4*labels.length ≤ queryArena :=
    current_arena_fits n remaining labels.length (initial.indices 30012) queryArena hSize hRemaining hReserve
  obtain ⟨headTicks,head,hHead,hHeadPc,hHeadClock,hHeadMeta,hHeadCount,hHeadSource,
    hHeadFront,hHeadArena,hHeadCounter,hHeadRead,hHeadWords,hOutcome,hHeadMem,hHeadIndex,hHeadReals⟩:=
    NLALargeAnnulusOuterHead.median_annulus_head radix m B polySource queryArena n
      (initial.indices 30011) (initial.indices 30012) hRadix hm p hMonic hDegree hUnit
      (labels.map values) hPos hValuesNorm initial hpc hMeta
      (by simpa only [List.length_map] using hCount) rfl rfl hRead
      (by simpa only [List.length_map] using hFresh) hPolyBefore
      (by simpa only [List.length_map] using hQueryBefore) hWords
  simp only [List.length_map] at hHeadClock hHeadCount hHeadFront
  have hMono:=roundOverhead_mono labels.length n hSize
  rcases hOutcome with hSuccess|hDisk
  · have hTag : head.indices 3≠0 := by
      obtain ⟨lastInput,roots,c,hC,hFacts,hTag⟩:=hSuccess
      exact hTag
    have hClock : headTicks ≤ roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B := by
      unfold roundOverhead at hMono ⊢
      omega
    exact ⟨headTicks,head,hHead,hClock,hHeadMeta,
      Or.inl ⟨hSuccess,by simpa only [if_neg hTag] using hHeadPc⟩,hHeadMem,hHeadIndex,hHeadReals⟩
  · have hHeadAtFilter : head.pc=address radix 9 := by
      simpa [hDisk.1] using hHeadPc
    have hHeadA : head.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)) :=
      (hHeadReals 6001 (by decide)).trans hA
    obtain ⟨suffixTicks,final,kept,hSuffix,hFinalPc,hSuffixClock,_,hKeep,hKeepPos,
      hHalf,hSubset,hNewCount,hNewSource,hNewFront,hNewRemaining,hNewFits,
      hNewRead,hSuffixMem,hSuffixIndex,hSuffixReals⟩:=
      filter_suffix radix m B (initial.indices 30011) (initial.indices 30012) remaining
        p hMonic hDegree values labels i hi z hMatch hFixed head hHeadAtFilter hHeadMeta.1
        hHeadCount hHeadSource hHeadArena hHeadFront (hHeadCounter.trans hCounter)
        hHeadMeta.2.2.2.2.1 hHeadMeta.2.2.2.2.2.1 hHeadA hHeadRead hFresh hDisk
    have hMetaFinal : Metadata m B polySource queryArena n final := by
      apply metadata_transfer m B polySource queryArena n head final hHeadMeta
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact hSuffixIndex _ (by decide) (by decide) (by decide) (by decide)
    have hReadFinal : ReadsComplex final.memory (final.indices 30011) (kept.map values) := by
      rw [hNewSource]
      exact hNewRead
    have hFitsFinal : final.indices 30011+2*kept.length ≤ final.indices 30012 := by
      rw [hNewSource]
      exact hNewFits
    have hReserveFinal : final.indices 30012+4*n*(remaining-1) ≤ queryArena := by
      rw [hNewFront]
      exact frontier_step n remaining labels.length (initial.indices 30012) queryArena hSize hRemaining hReserve
    have hWordsFinal : ∀ j < m+1,readComplex final.memory polySource j=p.coeff j := by
      intro j hj
      calc
        readComplex final.memory polySource j=readComplex head.memory polySource j := by
          unfold readComplex
          rw [hSuffixMem _ (by omega),hSuffixMem _ (by omega)]
        _=p.coeff j := hHeadWords j hj
    have hAFinal : final.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)) :=
      (hSuffixReals 6001 (by decide)).trans hHeadA
    have hPreparedFinal : Prepared m B polySource queryArena n (remaining-1) p values kept final :=
      ⟨hMetaFinal,hNewCount,hNewRemaining,(by omega),hReadFinal,hFitsFinal,
        (by rw [hNewFront];omega),hReserveFinal,hWordsFinal,hAFinal⟩
    have hAll : execute (outerProgram radix) (headTicks+suffixTicks) initial=some final := by
      rw [execute_add,hHead,Option.bind_some]
      exact hSuffix
    have hClock : headTicks+suffixTicks ≤ roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B := by
      calc
        headTicks+suffixTicks ≤ roundOverhead labels.length+NLALargeAnnulusChainExecution.chainClock radix m B := by
          unfold roundOverhead
          omega
        _ ≤ roundOverhead n+NLALargeAnnulusChainExecution.chainClock radix m B := Nat.add_le_add_right hMono _
    refine ⟨headTicks+suffixTicks,final,hAll,hClock,hMetaFinal,
      Or.inr ⟨kept,hKeep,hKeepPos,hHalf,hSubset,hPreparedFinal,hFinalPc,hNewFront⟩,?_,?_,?_⟩
    · intro x hx
      exact (hSuffixMem x hx).trans (hHeadMem x hx)
    · intro j hj
      exact (hSuffixIndex j (by omega) (by omega) (by omega) (by omega)).trans (hHeadIndex j hj)
    · intro j hj
      exact (hSuffixReals j (by omega)).trans (hHeadReals j hj)

end NLALargeAnnulusOuterRound
end
