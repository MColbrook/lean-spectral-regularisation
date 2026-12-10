module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixCacheWork

@[expose] public section

/-! Actual loop metadata and preserved input words discharge the checked
entry caller's counter/span obligations. Finite Cauchy sums are transported
only on their valid stored domains; no equality of out-of-range functions
or equality of the two rectangular ranks is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixLayout NLALocalIterationCauchyMatrixCache

theorem entry_sources_before {initial t : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t) (hb : SourcesBefore initial)
    (ha : α<leftRank initial) (hc : β<rightRank initial)
    (he : e<rightRank initial*leftRank initial) :
    NLALocalIterationCauchyEntryData.SourcesBefore t := by
  let n:=order initial
  let r:=rightRank initial
  let s:=leftRank initial
  let m:=queries initial
  let B:=frontier initial
  obtain ⟨hVGe,hDGe,hVSpan,hDSpan,hSeparate⟩:=reserved_spans n r s m B e he
  have hScratch:=arenaAfter_ge n m (scratchBase n r s m B) e
  constructor
  · change t.indices 112611<t.indices 112602
    rwa [h.leftRow,h.leftRank]
  · change t.indices 112612<t.indices 112601
    rwa [h.rightRow,h.rightRank]
  · change t.indices 112604+2*t.indices 112600 ≤ min (t.indices 112609) (t.indices 112610)
    rw [h.poles,h.count,h.value,h.derivative]
    exact hb.poles.trans (le_min hVGe hDGe)
  · change t.indices 112606+2*t.indices 112600*t.indices 112602 ≤
      min (t.indices 112609) (t.indices 112610)
    rw [h.left,h.count,h.leftRank,h.value,h.derivative]
    exact hb.left.trans (le_min hVGe hDGe)
  · change t.indices 112605+2*t.indices 112600*t.indices 112601 ≤
      min (t.indices 112609) (t.indices 112610)
    rw [h.right,h.count,h.rightRank,h.value,h.derivative]
    exact hb.right.trans (le_min hVGe hDGe)
  · change t.indices 112607+2*t.indices 112603 ≤ min (t.indices 112609) (t.indices 112610)
    rw [h.query,h.queries,h.value,h.derivative]
    exact hb.query.trans (le_min hVGe hDGe)
  · change t.indices 112609+2*t.indices 112603 ≤ t.indices 112608
    rw [h.value,h.queries,h.arena]
    exact (hSeparate.trans ((Nat.le_add_right _ _).trans hDSpan)).trans hScratch
  · change t.indices 112610+2*t.indices 112603 ≤ t.indices 112608
    rw [h.derivative,h.queries,h.arena]
    exact hDSpan.trans hScratch
  · change t.indices 112609+2*t.indices 112603 ≤ t.indices 112610 ∨
      t.indices 112610+2*t.indices 112603 ≤ t.indices 112609
    rw [h.value,h.queries,h.derivative]
    exact Or.inl hSeparate

theorem entry_away {initial t : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t) (hb : SourcesBefore initial)
    (hm : ∀ x,x<frontier initial → t.memory x=initial.memory x) (ha : Away initial) :
    NLALocalIterationCauchyEntryData.Away t := by
  intro j hj i hi
  have hj' : j<queries initial:=by
    change j<t.indices 112603 at hj
    rwa [h.queries] at hj
  have hi' : i<order initial:=by
    change i<t.indices 112600 at hi
    rwa [h.count] at hi
  change readComplex t.memory (t.indices 112607) j ≠ readComplex t.memory (t.indices 112604) i
  rw [h.query,h.poles]
  rw [NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
    (initial.indices 18) (queries initial) (frontier initial) hm hb.query j hj',
    NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
    (initial.indices 15) (order initial) (frontier initial) hm hb.poles i hi']
  exact ha j hj' i hi'

theorem entry_word_transport {initial t : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t) (hb : SourcesBefore initial)
    (hm : ∀ x,x<frontier initial → t.memory x=initial.memory x)
    (ha : α<leftRank initial) (hc : β<rightRank initial) :
    (∀ j<queries initial,NLALocalIterationCauchyEntryData.queryWords t j=queryWords initial j) ∧
    (∀ i<order initial,NLALocalIterationCauchyEntryData.poleWords t i=poleWords initial i) ∧
    (∀ i<order initial,NLALocalIterationCauchyEntryData.leftWords t i=leftWords initial α i) ∧
    (∀ i<order initial,NLALocalIterationCauchyEntryData.rightWords t i=rightWords initial β i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    change readComplex t.memory (t.indices 112607) j=_
    rw [h.query]
    exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
      (initial.indices 18) (queries initial) (frontier initial) hm hb.query j hj
  · intro i hi
    change readComplex t.memory (t.indices 112604) i=_
    rw [h.poles]
    exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
      (initial.indices 15) (order initial) (frontier initial) hm hb.poles i hi
  · intro i hi
    change readComplex t.memory (t.indices 112606) (t.indices 112600*t.indices 112611+i)=_
    rw [h.left,h.count,h.leftRow]
    have hIndex : order initial*α+i<order initial*leftRank initial := by
      simpa only [Nat.mul_comm] using
        NLARectangularTileGeometry.rectangular_index_lt (leftRank initial) (order initial) α i ha hi
    exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
      (leftSource initial) (order initial*leftRank initial) (frontier initial) hm
      (by simpa only [Nat.mul_assoc] using hb.left) _ hIndex
  · intro i hi
    change readComplex t.memory (t.indices 112605) (t.indices 112600*t.indices 112612+i)=_
    rw [h.right,h.count,h.rightRow]
    have hIndex : order initial*β+i<order initial*rightRank initial := by
      simpa only [Nat.mul_comm] using
        NLARectangularTileGeometry.rectangular_index_lt (rightRank initial) (order initial) β i hc hi
    exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory t.memory
      (rightSource initial) (order initial*rightRank initial) (frontier initial) hm
      (by simpa only [Nat.mul_assoc] using hb.right) _ hIndex

theorem entry_value_transport {initial t : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t) (hb : SourcesBefore initial)
    (hm : ∀ x,x<frontier initial → t.memory x=initial.memory x)
    (ha : α<leftRank initial) (hc : β<rightRank initial) (j : ℕ) (hj : j<queries initial) :
    NLAScalarCauchyNumeratorAlgebra.cauchySum (NLALocalIterationCauchyEntryData.order t)
      (NLALocalIterationCauchyEntryData.poleWords t) (NLALocalIterationCauchyEntryData.leftWords t)
      (NLALocalIterationCauchyEntryData.rightWords t) (NLALocalIterationCauchyEntryData.queryWords t j)=
        entryValue initial α β j := by
  obtain ⟨hq,hp,hl,hr⟩:=entry_word_transport h hb hm ha hc
  have hn : NLALocalIterationCauchyEntryData.order t=order initial:=h.count
  unfold entryValue NLAScalarCauchyNumeratorAlgebra.cauchySum
  rw [hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq j hj,hp i (Finset.mem_range.mp hi),hl i (Finset.mem_range.mp hi),hr i (Finset.mem_range.mp hi)]

theorem entry_derivative_transport {initial t : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t) (hb : SourcesBefore initial)
    (hm : ∀ x,x<frontier initial → t.memory x=initial.memory x)
    (ha : α<leftRank initial) (hc : β<rightRank initial) (j : ℕ) (hj : j<queries initial) :
    NLALocalIterationCauchyDerivativeAlgebra.derivativeSum (NLALocalIterationCauchyEntryData.order t)
      (NLALocalIterationCauchyEntryData.poleWords t) (NLALocalIterationCauchyEntryData.leftWords t)
      (NLALocalIterationCauchyEntryData.rightWords t) (NLALocalIterationCauchyEntryData.queryWords t j)=
        entryDerivative initial α β j := by
  obtain ⟨hq,hp,hl,hr⟩:=entry_word_transport h hb hm ha hc
  have hn : NLALocalIterationCauchyEntryData.order t=order initial:=h.count
  unfold entryDerivative NLALocalIterationCauchyDerivativeAlgebra.derivativeSum
  rw [hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq j hj,hp i (Finset.mem_range.mp hi),hl i (Finset.mem_range.mp hi),hr i (Finset.mem_range.mp hi)]

end NLALocalIterationCauchyMatrixEntry
end

