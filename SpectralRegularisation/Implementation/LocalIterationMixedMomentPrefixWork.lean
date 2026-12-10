module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentCacheWork

@[expose] public section

/-! The row values are identified with the original raw tables and all
earlier target outputs survive. Scratch buffers remain inside the one
explicit arena; no original input word or external high field is lost. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationMixedMomentExecutionData NLALocalIterationMixedMomentContraction
open NLALocalIterationMixedMomentGeometry

theorem prefix_after_row {initial before after : MachineState} {e : ℕ}
    (hp : Prefix initial e before) (he : e < initial.indices 0)
    (hC : initial.indices 15+2*(initial.indices 0*initial.indices 1) ≤ initial.indices 31)
    (hG : initial.indices 16+2*(initial.indices 0*(initial.indices 1*initial.indices 1)) ≤ initial.indices 31)
    (hr : RowResult (initial.indices 0) (initial.indices 1) (initial.indices 15) (initial.indices 16)
      (initial.indices 31) e before after) : Prefix initial (e+1) after := by
  let n:=initial.indices 0
  let m:=initial.indices 1
  let B:=initial.indices 31
  change RowResult n m (initial.indices 15) (initial.indices 16) B e before after at hr
  change e<n at he
  have hOrder:=layout n m B
  have hOut:=output_end n B e he
  have hMeaning:=rowForm_prefix n m (initial.indices 15) (initial.indices 16) B e
    initial.memory before.memory he hC hG (fun a ha=>hp.memory a (Or.inl ha))
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    by_cases hie : i.val=e
    · have hFin : i=⟨e,he⟩:=Fin.ext hie
      subst i
      exact hr.word.trans (congrArg (fun z : ℂ=>(z.re:ℂ)) hMeaning)
    · apply Eq.trans _ (hp.values i (by omega))
      have hI:=output_end n B i.val i.isLt
      apply Complex.ext
      · exact hr.memory _ (Or.inl (by omega)) (Or.inl (by omega))
      · exact hr.memory _ (Or.inl (by omega)) (Or.inl (by omega))
  · intro a ha
    change a<B ∨ finalEnd n m B ≤ a at ha
    apply Eq.trans (hr.memory a ?_ ?_) (hp.memory a ha)
    · omega
    · omega
  · intro i hi ho
    exact (hr.indices i hi ho).trans (hp.indices i hi ho)
  · intro i hi
    exact (hr.registers i hi).trans (hp.registers i hi)

theorem prefix_bump {initial s : MachineState} {e : ℕ} (h : Prefix initial e s) :
    Prefix initial e (countedLoopBump s 116016 116091 0) := by
  refine ⟨h.values,h.memory,?_,h.registers⟩
  intro i hi ho
  have hn : i≠116016:=by omega
  simpa only [countedLoopBump,Function.update_of_ne hn] using h.indices i hi ho

theorem cache_bump {initial s : MachineState} {e : ℕ} (h : Cache initial e s) :
    Cache initial (e+1) (countedLoopBump s 116016 116091 0) := by
  have hf (i : ℕ) (hi : i≠116016) : (countedLoopBump s 116016 116091 0).indices i=s.indices i := by
    simp only [countedLoopBump,Function.update_of_ne hi]
  refine ⟨(hf _ (by decide)).trans h.targets,(hf _ (by decide)).trans h.features,
    (hf _ (by decide)).trans h.coefficients,(hf _ (by decide)).trans h.moments,
    (hf _ (by decide)).trans h.old_frontier,(hf _ (by decide)).trans h.conjugate,
    (hf _ (by decide)).trans h.product,(hf _ (by decide)).trans h.pairing,
    (hf _ (by decide)).trans h.frontier,?_,(hf _ (by decide)).trans h.square,
    (hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.one,
    (hf _ (by decide)).trans h.two,(hf _ (by decide)).trans h.bits,?_⟩
  · simp [countedLoopBump,h.counter,h.one]
  · intro i hlo hhi
    exact (hf _ (by omega)).trans (h.metadata i hlo hhi)

end NLALocalIterationMixedMomentPrefix
end
