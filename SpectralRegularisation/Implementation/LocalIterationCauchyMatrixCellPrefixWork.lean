module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixCellWork

@[expose] public section

/-! The actual cell write preserves every earlier rectangular entry.
The proof uses exact two-word interval frames; only the current entry is
new, and no out-of-range memory-function equality is asserted. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixCellPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixLayout NLALocalIterationCauchyMatrixPrefix
  NLALocalIterationCauchyMatrixCell

theorem preserved_word {initial before after : MachineState} {α β e : ℕ}
    (h : Result initial before after α β e) (base i : ℕ)
    (hV : base+2*i+2 ≤ frontier initial+2*queries initial*e ∨
      frontier initial+2*queries initial*e+2*queries initial ≤ base+2*i)
    (hD : base+2*i+2 ≤ derivativeBase (order initial) (rightRank initial)
        (leftRank initial) (queries initial) (frontier initial)+2*queries initial*e ∨
      derivativeBase (order initial) (rightRank initial) (leftRank initial) (queries initial)
        (frontier initial)+2*queries initial*e+2*queries initial ≤ base+2*i)
    (hA : base+2*i+2 ≤ arenaAfter (order initial) (queries initial)
        (scratchBase (order initial) (rightRank initial) (leftRank initial)
          (queries initial) (frontier initial)) e ∨
      arenaAfter (order initial) (queries initial)
        (scratchBase (order initial) (rightRank initial) (leftRank initial)
          (queries initial) (frontier initial)) (e+1) ≤ base+2*i) :
    readComplex after.memory base i=readComplex before.memory base i := by
  apply Complex.ext
  · exact h.memory _ (by omega) (by omega) (by omega)
  · exact h.memory _ (by omega) (by omega) (by omega)

theorem prefix_after_cell {initial before after : MachineState} {α β e : ℕ}
    (hp : Prefix initial e before) (h : Result initial before after α β e)
    (ha : α<leftRank initial) (hb : β<rightRank initial)
    (hFlat : e=α*rightRank initial+β) : Prefix initial (e+1) after := by
  let n:=order initial
  let r:=rightRank initial
  let s:=leftRank initial
  let m:=queries initial
  let B:=frontier initial
  let D:=derivativeBase n r s m B
  let S:=scratchBase n r s m B
  let A:=arenaAfter n m S e
  let E:=arenaAfter n m S (e+1)
  have hFlatLocal : e=α*r+β:=hFlat
  have he : e<r*s := by
    rw [hFlatLocal]
    exact entry_lt _ _ _ _ ha hb
  obtain ⟨hVGe,hDGe,hVSpan,hDSpan,hSeparate⟩:=reserved_spans n r s m B e he
  have hSA : S ≤ A:=arenaAfter_ge n m S e
  have hAE : A ≤ E:=scalar_front_ge n m A
  have hBS : B ≤ S:=Nat.le_add_right _ _
  have hOldValue (f j : ℕ) (hf : f<e) (hj : j<m) :
      readComplex after.memory B (f*m+j)=readComplex before.memory B (f*m+j) := by
    have hBefore:=earlier_entry_word B m e f j hf hj
    apply preserved_word h B (f*m+j)
    · change B+2*(f*m+j)+2 ≤ B+2*m*e ∨ B+2*m*e+2*m ≤ B+2*(f*m+j)
      exact Or.inl (by omega)
    · change B+2*(f*m+j)+2 ≤ D+2*m*e ∨ D+2*m*e+2*m ≤ B+2*(f*m+j)
      exact Or.inl (by omega)
    · change B+2*(f*m+j)+2 ≤ A ∨ E ≤ B+2*(f*m+j)
      exact Or.inl (by omega)
  have hOldDerivative (f j : ℕ) (hf : f<e) (hj : j<m) :
      readComplex after.memory D (f*m+j)=readComplex before.memory D (f*m+j) := by
    have hBefore:=earlier_entry_word D m e f j hf hj
    apply preserved_word h D (f*m+j)
    · change D+2*(f*m+j)+2 ≤ B+2*m*e ∨ B+2*m*e+2*m ≤ D+2*(f*m+j)
      exact Or.inr (by omega)
    · change D+2*(f*m+j)+2 ≤ D+2*m*e ∨ D+2*m*e+2*m ≤ D+2*(f*m+j)
      exact Or.inl (by omega)
    · change D+2*(f*m+j)+2 ≤ A ∨ E ≤ D+2*(f*m+j)
      exact Or.inl (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha' b hb' hNew j hj
    change a*r+b<e+1 at hNew
    by_cases hOld : a*r+b<e
    · change readComplex after.memory B ((a*r+b)*m+j)=_
      rw [hOldValue (a*r+b) j hOld hj]
      exact hp.values a ha' b hb' hOld j hj
    · have hEq : a*r+b=α*r+β:=by omega
      obtain ⟨rfl,rfl⟩:=NLARectangularTileGeometry.rectangular_index_injective r a b α β hb' hb hEq
      exact h.values j hj
  · intro a ha' b hb' hNew j hj
    change a*r+b<e+1 at hNew
    by_cases hOld : a*r+b<e
    · change readComplex after.memory D ((a*r+b)*m+j)=_
      rw [hOldDerivative (a*r+b) j hOld hj]
      exact hp.derivatives a ha' b hb' hOld j hj
    · have hEq : a*r+b=α*r+β:=by omega
      obtain ⟨rfl,rfl⟩:=NLARectangularTileGeometry.rectangular_index_injective r a b α β hb' hb hEq
      exact h.derivatives j hj
  · intro x hx
    change x<B ∨ E ≤ x at hx
    have hV : x<B+2*m*e ∨ B+2*m*e+2*m ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hD : x<D+2*m*e ∨ D+2*m*e+2*m ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hScratch : x<A ∨ E ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr hx
    have hOld : x<B ∨ A ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (hAE.trans hx)
    exact (h.memory x hV hD hScratch).trans (hp.memory x hOld)
  · intro i hi h99 hout
    exact (h.indices i hi h99 hout).trans (hp.indices i hi h99 hout)
  · intro i hi
    exact (h.registers i hi).trans (hp.registers i hi)

end NLALocalIterationCauchyMatrixCellPrefix
end

