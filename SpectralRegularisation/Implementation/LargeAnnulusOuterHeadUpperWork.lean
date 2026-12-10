module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterMedianPrefixUpperWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterHeadWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterMedianPrefixWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterInitializationWork

@[expose] public section

/-! One actual median prefix followed by the complete executed annulus chain.
Median bounds and every query argument are derived from the stored candidate
words. The output alternative is physical, and polynomial/candidate arrays,
persistent metadata, prefix memory and high registers retain their frames. -/
/-! Attribution: the frozen LargeAnnulusOuterHeadWork proof is reused below.
Only the stated upper-memory frame is strengthened; unchanged proof material
receives zero repeated credit. Original source SHA256 509942325eee3d66cb22ee1adbe9204a0eb316c688afe373974329451c062f3c. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterHeadUpper
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLALargeAnnulusOuterProgram NLALargeAnnulusOuterCalls
  NLALargeAnnulusOuterInitialization

open NLALargeAnnulusOuterHead

def memoryEnd (radix m B queryArena : ℕ) : ℕ :=
  queryArena+NLAReadOnlyRadiiSetup.workspaceEnd radix m B queryArena

theorem median_annulus_head (radix m B polySource queryArena n source F : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (xs : List ℂ) (hPos : 0 < xs.length) (hNorm : ∀ z ∈ xs,‖z‖ ≤ 2)
    (initial : MachineState) (hpc : initial.pc=address radix 3)
    (hMeta : Metadata m B polySource queryArena n initial)
    (hCount : initial.indices 30010=xs.length) (hSource : initial.indices 30011=source)
    (hFront : initial.indices 30012=F) (hRead : ReadsComplex initial.memory source xs)
    (hFresh : source+2*xs.length ≤ F) (hPolyBefore : polySource+2*(m+1) ≤ F)
    (hQueryBefore : F+4*xs.length ≤ queryArena)
    (hWords : ∀ i < m+1,readComplex initial.memory polySource i=p.coeff i) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=(if final.indices 3=0 then address radix 9 else address radix 13) ∧
      ticks ≤ 2*(Nat.clog 2 xs.length*(36*xs.length+7))+12*xs.length+71+
        NLALargeAnnulusChainExecution.chainClock radix m B ∧
      Metadata m B polySource queryArena n final ∧
      final.indices 30010=xs.length ∧ final.indices 30011=source ∧
      final.indices 30012=F+4*xs.length ∧ final.indices 30013=F ∧
      final.indices 30014=initial.indices 30014 ∧
      ReadsComplex final.memory source xs ∧
      (∀ i < m+1,readComplex final.memory polySource i=p.coeff i) ∧
      NLALargeAnnulusChainInterpreted.Outcome radix m B polySource queryArena p
        (NLACoordinateMedian.centre xs) final ∧
      (∀ x,x < F ∨ memoryEnd radix m B queryArena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,31000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,4800 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨hM,hPoly,hQuery,hB,hZero,hOne,hN,hBudget⟩:=hMeta
  obtain ⟨prefixTicks,query,hPrefix,hQueryPc,hPrefixClock,h0,h15,h17,h197,
    hNextFront,hSortArena,hCentre,hCandidateRead,hPrefixMem,hPrefixIndex,hPrefixReals⟩:=
    NLALargeAnnulusOuterMedianPrefixUpper.median_prefix radix source F xs hPos
      initial hpc hCount hSource hFront hZero hRead hFresh
  have hQueryMeta : Metadata m B polySource queryArena n query := by
    apply metadata_transfer m B polySource queryArena n initial query
      ⟨hM,hPoly,hQuery,hB,hZero,hOne,hN,hBudget⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact hPrefixIndex _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQueryWords : ∀ i < m+1,readComplex query.memory polySource i=p.coeff i := by
    intro i hi
    calc
      readComplex query.memory polySource i=readComplex initial.memory polySource i := by
        unfold readComplex
        rw [hPrefixMem _ (by omega),hPrefixMem _ (by omega)]
      _=p.coeff i := hWords i hi
  have hCentreNorm : ‖NLACoordinateMedian.centre xs‖ ≤ 3 :=
    NLACoordinateMedian.centre_norm_le_three xs hPos hNorm
  obtain ⟨chainTicks,final,hChain,hFinalPc,hChainClock,hFrame,hChainMeta,hOutcome⟩:=
    chain_call radix m B polySource queryArena hRadix hm p (NLACoordinateMedian.centre xs)
      hMonic hDegree hUnit hCentreNorm (by omega) query hQueryPc
      (h0.trans hM) (h15.trans hPoly) (h17.trans hQuery) (h197.trans hB)
      hQueryMeta.2.2.2.2.1 hCentre hQueryWords
  have hProtected : ∀ i,30004 ≤ i → i ≤ 30015 → final.indices i=query.indices i := by
    intro i hLow hHigh
    exact hFrame.2.2.1 i (by omega) (chain_scratch_mid_disjoint i hLow hHigh)
  obtain ⟨hChainM,hChainSource,hChainArena,hChainB,_,_⟩:=hChainMeta
  have hMetaFinal : Metadata m B polySource queryArena n final :=
    ⟨hChainM,hChainSource,hChainArena,hChainB,
      (hProtected 30004 (by decide) (by decide)).trans hQueryMeta.2.2.2.2.1,
      (hProtected 30005 (by decide) (by decide)).trans hQueryMeta.2.2.2.2.2.1,
      (hProtected 30006 (by decide) (by decide)).trans hQueryMeta.2.2.2.2.2.2.1,
      (hProtected 30015 (by decide) (by decide)).trans hQueryMeta.2.2.2.2.2.2.2⟩
  have hAll : execute (outerProgram radix) (prefixTicks+chainTicks) initial=some final := by
    rw [execute_add,hPrefix,Option.bind_some]
    exact hChain
  refine ⟨prefixTicks+chainTicks,final,hAll,hFinalPc,(by omega),hMetaFinal,
    (hProtected 30010 (by decide) (by decide)).trans
      ((hPrefixIndex 30010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCount),
    (hProtected 30011 (by decide) (by decide)).trans
      ((hPrefixIndex 30011 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSource),
    (hProtected 30012 (by decide) (by decide)).trans hNextFront,
    (hProtected 30013 (by decide) (by decide)).trans hSortArena,
    (hProtected 30014 (by decide) (by decide)).trans
      (hPrefixIndex 30014 (by decide) (by decide) (by decide) (by decide) (by decide)),
    ?_,hFrame.1,hOutcome,?_,?_,?_⟩
  · intro j hj
    have hw:=hCandidateRead j hj
    rw [hFrame.2.1 _ (Or.inl (by omega)),hFrame.2.1 _ (Or.inl (by omega))]
    exact hw
  · intro x hx
    have hChainOutside : x < queryArena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B queryArena ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by unfold memoryEnd at hx;omega)
    have hMedianOutside : x < F ∨ F+4*xs.length ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by unfold memoryEnd at hx;omega)
    exact (hFrame.2.1 x hChainOutside).trans (hPrefixMem x hMedianOutside)
  · intro i hi
    exact (hFrame.2.2.1 i (by omega) (chain_scratch_high_disjoint i hi)).trans
      (hPrefixIndex i (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (hFrame.2.2.2 i hi).trans (hPrefixReals i (by omega))

end NLALargeAnnulusOuterHeadUpper
end
