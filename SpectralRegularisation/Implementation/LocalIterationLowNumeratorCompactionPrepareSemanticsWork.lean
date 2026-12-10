module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPrepareWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionSpansWork

@[expose] public section

/-! The actual H adjoint preserves every constructed GS field. The
ordinary row table is identified with current coefficients after execution. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionPrepareSemantics
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorCompactionPrepare NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorGSSpans

theorem before_adjoint_buffer (d r F : ℕ) :
    basisStar d r F+2*r*d <= squareAdjBuffer d r F ∧
    coefficientStar d r F+2*r*r <= squareAdjBuffer d r F ∧
    NLALocalIterationLowNumeratorLayout.norms d r F+r <= squareAdjBuffer d r F ∧
    squareAdjBuffer d r F <= coefficientPlain d r F := by
  dsimp [squareAdjBuffer,coefficientPlain,coefficientTempStar,normalizedStar,
    NLALocalIterationLowNumeratorLayout.normalized,NLALocalIterationLowNumeratorLayout.residual,
    sumVector,basisPlain,transposeBuffer,NLALocalIterationLowNumeratorLayout.projection,
    NLALocalIterationLowNumeratorLayout.input,NLALocalIterationLowNumeratorLayout.norms,coefficientStar]
  ring_nf
  omega

theorem arrays_preserved {original initial final : MachineState} {e : ℕ}
    (h : Result original e 0 initial final) :
    basis original final=basis original initial ∧ coefficients original final=coefficients original initial ∧
    flags original final=flags original initial := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let T:=squareAdjBuffer d r F
  let D:=coefficientPlain d r F
  have hBounds:=before_adjoint_buffer d r F
  have hMem : ∀ a,a < T → final.memory a=initial.memory a:=by
    intro a ha
    exact h.memory a (Or.inl ha) (Or.inl (lt_of_lt_of_le ha hBounds.2.2.2))
  refine ⟨?_,?_,?_⟩
  · funext i k
    change star (readComplex final.memory (basisStar d r F) (k.val*d+i.val))=
      star (readComplex initial.memory (basisStar d r F) (k.val*d+i.val))
    congr 1
    have hEnd:=NLAGeneralRectangularProductWords.left_end (basisStar d r F) r d k.val i.val k.isLt i.isLt
    apply Complex.ext <;> apply hMem <;> change _ < T
    all_goals have hB:=hBounds.1;omega
  · funext k j
    change star (readComplex final.memory (coefficientStar d r F) (j.val*r+k.val))=
      star (readComplex initial.memory (coefficientStar d r F) (j.val*r+k.val))
    congr 1
    have hEnd:=NLAGeneralRectangularProductWords.left_end (coefficientStar d r F) r r j.val k.val j.isLt k.isLt
    apply Complex.ext <;> apply hMem <;> change _ < T
    all_goals have hB:=hBounds.2.1;omega
  · funext k
    apply hMem
    have hk:=k.isLt
    have hB:=hBounds.2.2.1
    change NLALocalIterationLowNumeratorLayout.norms d r F+k.val < T
    omega

theorem invariant_preserved {original initial final : MachineState} {e : ℕ}
    (h : Result original e 0 initial final) (hs : Invariant original e initial) :
    Invariant original e final := by
  obtain ⟨hU,hH,hN⟩:=arrays_preserved h
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  have hT : Within original (squareAdjBuffer d r F) (2*r):=
    NLALocalIterationLowNumeratorCompactionSpans.block_within original _ _
      (by simp [NLALocalIterationLowNumeratorCompactionSpans.blocks,d,r,F])
  have hD : Within original (coefficientPlain d r F) (2*r*r):=
    NLALocalIterationLowNumeratorCompactionSpans.block_within original _ _
      (by simp [NLALocalIterationLowNumeratorCompactionSpans.blocks,d,r,F])
  refine ⟨h.toCore,hs.processed_le,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hU] using hs.orthogonal
  · simpa only [hU] using hs.column_span
  · simpa only [hU,hN] using hs.flags_actual
  · simpa only [hN] using hs.flags_window
  · simpa only [hU] using hs.future_basis
  · simpa only [hH] using hs.future_coefficients
  · simpa only [hH] using hs.past_future_coefficients
  · simpa only [hU,hH] using hs.reconstruction
  · intro a ha
    exact (h.memory a (outside_span hT ha) (by
      simpa only [Nat.mul_assoc] using outside_span hD ha)).trans (hs.memory a ha)
  · intro i hi
    exact (h.indices i hi).trans (hs.indices i hi)
  · intro i hi
    exact (h.registers i hi).trans (hs.registers i hi)

theorem current_words {original initial final : MachineState} {e : ℕ}
    (h : Result original e 0 initial final) :
    ∀ i j : Fin (original.indices 1),readComplex final.memory
      (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (i.val*original.indices 1+j.val)=
      coefficients original final i j := by
  intro i j
  rw [(arrays_preserved h).2.1]
  exact h.words i j

end NLALocalIterationLowNumeratorCompactionPrepareSemantics
end
