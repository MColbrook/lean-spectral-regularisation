module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterInvariantWork

@[expose] public section

/-! Live-prefix transfer for the canonical outer invariant. Its hypotheses
are ordinary component frame conclusions, not substitute execution traces. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterFrame
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFullGcdOuterInvariant
open NLAPolynomialFullGcdNonbaseMemory
open NLAResultantScalarFactorMachine (word)

theorem LoopInvariant.reframe {originalF originalG f g : Polynomial ℂ} {size cut : ℕ}
    {old new : MachineState} (h : LoopInvariant originalF originalG size cut f g old)
    (hIndices : ∀ i ∈ ([15000,15001,15004,15005,15010,15011,15012,15013,15040] : List ℕ),
      new.indices i=old.indices i)
    (hFront : old.indices 15014 ≤ new.indices 15014)
    (hMemory : ∀ x, x < old.indices 15014 → new.memory x=old.memory x)
    (hWeight : word new 64 65=word old 64 65) :
    LoopInvariant originalF originalG size cut f g new := by
  have eqZero:=hIndices 15040 (by simp)
  have eqCap:=hIndices 15000 (by simp)
  have eqSize:=hIndices 15001 (by simp)
  have eqN:=hIndices 15010 (by simp)
  have eqM:=hIndices 15011 (by simp)
  have eqF:=hIndices 15012 (by simp)
  have eqG:=hIndices 15013 (by simp)
  have eqR:=hIndices 15004 (by simp)
  have eqCount:=hIndices 15005 (by simp)
  refine {h with
    zero:=eqZero.trans h.zero
    capacity:=eqCap.trans h.capacity
    saved_size:=eqSize.trans h.saved_size
    count_f:=by simpa only [eqN] using h.count_f
    count_g:=by simpa only [eqM] using h.count_g
    degree_f:=by simpa only [eqN] using h.degree_f
    degree_g:=by simpa only [eqM] using h.degree_g
    f_before:=by simpa only [eqF,eqN] using h.f_before.trans hFront
    g_before:=by simpa only [eqG,eqM] using h.g_before.trans hFront
    f_words:=?_
    g_words:=?_
    matrix_count:=by simpa only [eqCount] using h.matrix_count
    matrix_before:=by simpa only [eqR,eqCount] using h.matrix_before.trans hFront
    matrix_words:=?_
    matrix_support:=by simpa only [eqCount] using h.matrix_support
    weight:=hWeight.trans h.weight }
  · intro i hi
    rw [eqF]
    have hi' : i < old.indices 15010 := by simpa only [eqN] using hi
    exact (readComplex_transfer_below old.memory new.memory (old.indices 15012) (old.indices 15010)
      (old.indices 15014) h.f_before hMemory i hi').trans (h.f_words i hi')
  · intro i hi
    rw [eqG]
    have hi' : i < old.indices 15011 := by simpa only [eqM] using hi
    exact (readComplex_transfer_below old.memory new.memory (old.indices 15013) (old.indices 15011)
      (old.indices 15014) h.g_before hMemory i hi').trans (h.g_words i hi')
  · rw [eqR,eqCount]
    exact transformWords_transfer_below old.memory new.memory (old.indices 15004) (old.indices 15005)
      (old.indices 15014) _ h.matrix_before hMemory h.matrix_words

end NLAPolynomialFullGcdOuterFrame
end
