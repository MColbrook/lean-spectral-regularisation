module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPositiveWordsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionEmbeddingWork

@[expose] public section

/-! Exact copied-table invariant after an actual positive branch. Every
new row is copied from its original source index; both directions of
positive-flag coverage and strict original order are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionCopiedStep
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCompactionData NLALocalIterationLowNumeratorCompactionEmbedding
open NLALocalIterationLowNumeratorCompactionPositiveExecution
open NLALocalIterationLowNumeratorCompactionPositiveWords NLALocalIterationLowNumeratorLayout

theorem source_basis {original input s : MachineState} {j q : ℕ} (h : Prefix original input j q s)
    (k : Fin (original.indices 1)) (i : Fin (original.indices 0)) :
    readComplex s.memory (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) (k.val*original.indices 0+i.val)=
    readComplex input.memory (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) (k.val*original.indices 0+i.val) := by
  have hEnd:=NLAGeneralRectangularProductWords.left_end
    (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) (original.indices 1) (original.indices 0)
    k.val i.val k.isLt i.isLt
  have hBound:=NLALocalIterationLowNumeratorCompactionSpans.basis_source_before_compact
    (original.indices 0) (original.indices 1) (original.indices 31)
  apply Complex.ext <;> apply h.source <;> omega

theorem source_coefficients {original input s : MachineState} {j q : ℕ} (h : Prefix original input j q s)
    (k l : Fin (original.indices 1)) :
    readComplex s.memory (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (k.val*original.indices 1+l.val)=
    readComplex input.memory (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (k.val*original.indices 1+l.val) := by
  have hEnd:=NLAGeneralRectangularProductWords.left_end
    (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (original.indices 1) (original.indices 1)
    k.val l.val k.isLt l.isLt
  have hBound:=NLALocalIterationLowNumeratorCompactionSpans.coefficient_source_before_compact
    (original.indices 0) (original.indices 1) (original.indices 31)
  apply Complex.ext <;> apply h.source <;> omega

theorem copied_positive {original input initial final : MachineState} {j q : ℕ}
    (hOld : Prefix original input j q initial) (h : Result original j q initial final)
    (hj : j < original.indices 1) (hCurrent : initial.registers 64=sourceFlag original input ⟨j,hj⟩)
    (hSign : 0 < sourceFlag original input ⟨j,hj⟩) :
    Copied original input final (j+1) (q+1) := by
  have hq : q < original.indices 1:=lt_of_le_of_lt hOld.active_le hj
  rcases hOld.copied with ⟨f,hInj,hOrdered,hRange,hPositive,hCoverage,hBasis,hCoeff,hFlags⟩
  refine ⟨extend f j hj,extend_injective f j hj hInj hRange,
    extend_ordered f j hj hOrdered hRange,extend_range f j hj hRange,
    extend_positive f j hj _ hPositive hSign,extend_coverage f j hj _ hCoverage,?_,?_,?_⟩
  · intro t i
    by_cases ht : t.val < q
    · have hf : extend f j hj t=f ⟨t.val,ht⟩:=by simp [extend,ht]
      rw [hf]
      exact (old_basis h hq ⟨t.val,ht⟩ i).trans (hBasis ⟨t.val,ht⟩ i)
    · have htq : t.val=q:=by have hh:=t.isLt;omega
      have hf : extend f j hj t=⟨j,hj⟩:=by simp [extend,ht]
      rw [hf,htq]
      exact (fresh_basis h hq i).trans (source_basis hOld ⟨j,hj⟩ i)
  · intro t k
    by_cases ht : t.val < q
    · have hf : extend f j hj t=f ⟨t.val,ht⟩:=by simp [extend,ht]
      rw [hf]
      exact (old_coefficients h hq ⟨t.val,ht⟩ k).trans (hCoeff ⟨t.val,ht⟩ k)
    · have htq : t.val=q:=by have hh:=t.isLt;omega
      have hf : extend f j hj t=⟨j,hj⟩:=by simp [extend,ht]
      rw [hf,htq]
      exact (fresh_coefficients h hj hq k).trans (source_coefficients hOld ⟨j,hj⟩ k)
  · intro t
    by_cases ht : t.val < q
    · have hf : extend f j hj t=f ⟨t.val,ht⟩:=by simp [extend,ht]
      rw [hf]
      exact (old_flags h hq ⟨t.val,ht⟩).trans (hFlags ⟨t.val,ht⟩)
    · have htq : t.val=q:=by have hh:=t.isLt;omega
      have hf : extend f j hj t=⟨j,hj⟩:=by simp [extend,ht]
      rw [hf,htq]
      exact (NLALocalIterationLowNumeratorCompactionPositiveFrames.exact_frames h).2.2.2.trans hCurrent

theorem copied_skip {original input initial final : MachineState} {j q : ℕ}
    (hOld : Copied original input initial j q) (hj : j < original.indices 1)
    (hSign : ¬0 < sourceFlag original input ⟨j,hj⟩) (hMemory : final.memory=initial.memory) :
    Copied original input final (j+1) q := by
  rcases hOld with ⟨f,hInj,hOrdered,hRange,hPositive,hCoverage,hBasis,hCoeff,hFlags⟩
  refine ⟨f,hInj,hOrdered,fun t=>Nat.lt_succ_of_lt (hRange t),hPositive,?_,?_,?_,?_⟩
  · intro k hk hp
    have hkOld : k.val < j:=by
      by_contra hn
      have he : k=⟨j,hj⟩:=by
        apply Fin.ext
        change k.val=j
        omega
      exact hSign (he ▸ hp)
    exact hCoverage k hkOld hp
  · intro t i
    rw [hMemory]
    exact hBasis t i
  · intro t k
    rw [hMemory]
    exact hCoeff t k
  · intro t
    rw [hMemory]
    exact hFlags t

end NLALocalIterationLowNumeratorCompactionCopiedStep
end
