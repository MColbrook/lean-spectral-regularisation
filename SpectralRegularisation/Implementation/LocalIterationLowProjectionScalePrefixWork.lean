module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleCacheWork

@[expose] public section

/-! In-place normalized coefficient prefix. Flags remain below the
coefficient block, and the current unprocessed word still equals input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScalePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowProjectionScaleData

theorem prefix_after_row {count norms P e : ℕ} {initial before after : MachineState}
    (hp : Prefix count norms P e initial before) (he : e < count) (hs : norms+count <= P)
    (hr : RowResult norms P e before after) : Prefix count norms P (e+1) initial after := by
  have hFlag : before.memory (norms+e)=initial.memory (norms+e):=hp.memory _ (Or.inl (by omega))
  have hCurrent : readComplex before.memory P e=readComplex initial.memory P e := by
    apply Complex.ext
    · exact hp.memory _ (Or.inr (by omega))
    · exact hp.memory _ (Or.inr (by omega))
  have hWord:=hr.word
  rw [hFlag,hCurrent] at hWord
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    by_cases hke : k.val=e
    · simpa only [hke] using hWord
    · apply Eq.trans _ (hp.words k (by omega))
      apply Complex.ext
      · exact hr.memory _ (Or.inl (by change P+2*k.val < P+2*e;omega))
      · exact hr.memory _ (Or.inl (by change P+2*k.val+1 < P+2*e;omega))
  · intro a ha
    exact (hr.memory a (by omega)).trans (hp.memory a (by omega))
  · intro i hi
    exact (hr.indices i hi).trans (hp.indices i hi)
  · intro i hi
    exact (hr.registers i hi).trans (hp.registers i hi)

theorem prefix_bump {count norms P e : ℕ} {initial s : MachineState}
    (h : Prefix count norms P e initial s) :
    Prefix count norms P e initial (countedLoopBump s 119073 119091 0) := by
  refine ⟨h.words,h.memory,?_,h.registers⟩
  intro i hi
  have hn : i≠119073:=by unfold Outside at hi;omega
  simpa only [countedLoopBump,Function.update_of_ne hn] using h.indices i hi

theorem cache_bump {count norms P e : ℕ} {s : MachineState} (h : Cache count norms P e s) :
    Cache count norms P (e+1) (countedLoopBump s 119073 119091 0) := by
  have hf (i : ℕ) (hi : i≠119073) :
      (countedLoopBump s 119073 119091 0).indices i=s.indices i := by
    simp only [countedLoopBump,Function.update_of_ne hi]
  refine ⟨⟨(hf _ (by decide)).trans h.count_eq,(hf _ (by decide)).trans h.norms_eq,
    (hf _ (by decide)).trans h.source_eq⟩,?_,
    (hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.one,
    (hf _ (by decide)).trans h.two⟩
  simp [countedLoopBump,h.counter,h.one]

end NLALocalIterationLowProjectionScalePrefix
end
