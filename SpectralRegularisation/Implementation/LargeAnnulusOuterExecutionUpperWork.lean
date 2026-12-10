module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterLoopUpperWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterExecutionWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterLoopWork
public import SpectralRegularisation.Implementation.FixedDerivativeLabelRetentionWork

@[expose] public section

/-! Ordinary-input endpoint of the actual large-degree outer controller.
One derivative zero/occurrence label is derived before execution, using the
existing canonical-root capture theorem. The computed depth, future query
states, filter history and successful output are never input assumptions.
The earlier recursive derivative approximation and precision-cache promises
remain explicit; discharging them belongs to the enclosing root algorithm. -/
/-! Attribution: the frozen LargeAnnulusOuterExecutionWork proof is reused below.
Only the stated upper-memory frame is strengthened; unchanged proof material
receives zero repeated credit. Original source SHA256 f595a5b24e92dfd6fd9e89e0bb610884cff8e4b5ad7bc7e3c77c461cd1f3eb4d. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterExecutionUpper
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterFilterSuffix NLALargeAnnulusOuterBudget NLALargeAnnulusOuterRound

open NLALargeAnnulusOuterExecution NLALargeAnnulusOuterHeadUpper

theorem outerProgram_correct {α : Type*} (radix m B polySource queryArena source frontier : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : α → ℂ) (labels : List α) (hNorm : ∀ i ∈ labels,‖values i‖ ≤ 2)
    (hApprox : ∀ z : ℂ,((Polynomial.derivative)^[NLARootSplitNumerics.derivativeOrder m] p).IsRoot z →
      ∃ i ∈ labels,‖values i-z‖ ≤ NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hPoly : initial.indices 15=polySource) (hQuery : initial.indices 17=queryArena)
    (hB : initial.indices 197=B) (hN : initial.indices 18=labels.length)
    (hSource : initial.indices 19=source) (hFront : initial.indices 20=frontier)
    (hRead : ReadsComplex initial.memory source (labels.map values))
    (hFresh : source+2*labels.length ≤ frontier) (hPolyBefore : polySource+2*(m+1) ≤ frontier)
    (hQuerySpace : frontier+4*labels.length*budget labels.length ≤ queryArena)
    (hWords : ∀ j < m+1,readComplex initial.memory polySource j=p.coeff j)
    (hA : initial.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ))) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      ticks ≤ outerClock radix m B labels.length ∧ Halted (outerProgram radix) final ∧
      final.pc=address radix 13 ∧ Metadata m B polySource queryArena labels.length final ∧
      Success radix m B polySource queryArena p final ∧
      (∀ x,x < frontier ∨ memoryEnd radix m B queryArena ≤ x → final.memory x=initial.memory x) ∧
      (∀ j,31000 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,4800 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨hHalf,hLt,_⟩:=derivative_parameters m hm
  obtain ⟨z,i,hi,_,hMatch,hCapture⟩:=
    NLACanonicalRootCountTransport.exists_fixed_derivative_label p m
      (NLARootSplitNumerics.derivativeOrder m) hDegree hMonic hHalf hLt
      ((m+3 : ℕ):ℝ) (NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
      (derivative_scale m hm) values labels hApprox
  have hFixed : FixedCapture m p z := hCapture
  obtain ⟨ready,hInit,hReadyPc,hReadyMeta,hReadyCount,hReadySource,hReadyFront,
    hReadyRemaining,hInitMem,hInitReals,hInitIndex⟩:=initial_prefix radix initial hpc
  have hMetaReady : Metadata m B polySource queryArena labels.length ready := by
    simpa only [hM,hB,hPoly,hQuery,hN] using hReadyMeta
  have hCountReady : ready.indices 30010=labels.length := hReadyCount.trans hN
  have hSourceReady : ready.indices 30011=source := hReadySource.trans hSource
  have hFrontReady : ready.indices 30012=frontier := hReadyFront.trans hFront
  have hRemainingReady : ready.indices 30014=budget labels.length := by
    simpa only [hN] using hReadyRemaining
  have hReadReady : ReadsComplex ready.memory (ready.indices 30011) (labels.map values) := by
    rw [hSourceReady,hInitMem]
    exact hRead
  have hWordsReady : ∀ j < m+1,readComplex ready.memory polySource j=p.coeff j := by
    rw [hInitMem]
    exact hWords
  have hPrepared : Prepared m B polySource queryArena labels.length (budget labels.length)
      p values labels ready :=
    ⟨hMetaReady,hCountReady,hRemainingReady,le_rfl,hReadReady,
      (by rw [hSourceReady,hFrontReady];exact hFresh),
      (by rw [hFrontReady];exact hPolyBefore),(by rw [hFrontReady];exact hQuerySpace),hWordsReady,
      (congrFun hInitReals 6001).trans hA⟩
  obtain ⟨loopTicks,final,hLoop,hLoopClock,hHalt,hFinalPc,hMetaFinal,hSuccess,
    hLoopMem,hLoopIndex,hLoopReals⟩:=
    NLALargeAnnulusOuterLoopUpper.loop_correct radix m B polySource queryArena labels.length hRadix hm
      p hMonic hDegree hUnit values i z hMatch hFixed (budget labels.length) 0 labels ready
      (budget_pos labels.length) (by omega) (by simp) hi hNorm hReadyPc hPrepared
  have hInitExact : execute (outerProgram radix) (3*Nat.clog 2 labels.length+21) initial=some ready := by
    simpa only [hN] using hInit
  have hAll : execute (outerProgram radix) ((3*Nat.clog 2 labels.length+21)+loopTicks) initial=some final := by
    rw [execute_add,hInitExact,Option.bind_some]
    exact hLoop
  refine ⟨(3*Nat.clog 2 labels.length+21)+loopTicks,final,hAll,
    Nat.add_le_add_left hLoopClock _,hHalt,hFinalPc,hMetaFinal,hSuccess,?_,?_,?_⟩
  · intro x hx
    have hXready : x < ready.indices 30012 ∨ memoryEnd radix m B queryArena ≤ x := by
      rw [hFrontReady];exact hx
    exact (hLoopMem x hXready).trans (congrFun hInitMem x)
  · intro j hj
    exact (hLoopIndex j hj).trans (hInitIndex j (by omega))
  · intro j hj
    exact (hLoopReals j hj).trans (congrFun hInitReals j)

end NLALargeAnnulusOuterExecutionUpper
end
