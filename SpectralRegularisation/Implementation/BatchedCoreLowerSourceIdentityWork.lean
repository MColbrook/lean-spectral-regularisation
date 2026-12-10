module

public import SpectralRegularisation.Implementation.BatchedCoreOriginalLowWindowWork
public import SpectralRegularisation.Implementation.BatchedCoreSharedLowerCorrectnessWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreLowerSourceIdentity
open NLABatchedCoreTwoProductData NLABatchedCoreWeightChunkModel
open NLABatchedCoreLowerCanonicalAlgebra NLABatchedCoreOriginalLowWindow
open NLAPolynomialCoefficientArrayView NLABatchedPolynomialSplit

def originalLeft (L : Layout) (initial : ℕ → ℝ) : Matrix (Fin L.alpha) (Fin L.channels) (Polynomial ℂ) :=
  fun a inner => rowPolynomial initial L.left (twicePrecision L) (a.val*L.channels+inner.val)
def originalRight (L : Layout) (initial : ℕ → ℝ) : Matrix (Fin L.beta) (Fin L.channels) (Polynomial ℂ) :=
  fun col inner => rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner.val)
def sourceLower (L : Layout) (initial : ℕ → ℝ) (col : Fin L.beta) : Polynomial ℂ :=
  Polynomial.X^L.shift*NLABatchedModularCore.weighted
    (fun a : Fin L.alpha => originalWeight L initial a.val)
    (NLABatchedModularCore.lowMatrix L.halfPrecision (originalLeft L initial)*
      (NLABatchedModularCore.lowMatrix L.halfPrecision (originalRight L initial)).transpose) col

theorem canonicalLower_low_ranges (L : Layout) (initial : ℕ → ℝ) (col : ℕ) (hc : col<L.beta) :
    canonicalLower L initial col=Polynomial.X^L.shift*(∑ a∈Finset.range L.alpha,
      originalWeight L initial a*(∑ inner∈Finset.range L.channels,
        low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (a*L.channels+inner))*
        low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col*L.channels+inner)))) := by
  unfold canonicalLower
  apply congrArg (fun p : Polynomial ℂ => Polynomial.X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun p : Polynomial ℂ => originalWeight L initial a*p)
  apply Finset.sum_congr rfl
  intro inner hi
  rw [left_window_low L initial a inner (Finset.mem_range.mp ha) (Finset.mem_range.mp hi),
    right_window_low L initial inner col (Finset.mem_range.mp hi) hc]

theorem canonicalLower_eq_sourceLower (L : Layout) (initial : ℕ → ℝ) (col : Fin L.beta) :
    canonicalLower L initial col.val=sourceLower L initial col := by
  rw [canonicalLower_low_ranges L initial col.val col.isLt]
  unfold sourceLower NLABatchedModularCore.weighted
  simp only [Matrix.mul_apply,NLABatchedModularCore.lowMatrix,Matrix.transpose_apply,originalLeft,originalRight]
  apply congrArg (fun p : Polynomial ℂ => Polynomial.X^L.shift*p)
  symm
  calc
    _ = ∑ a : Fin L.alpha,originalWeight L initial a.val*(∑ inner∈Finset.range L.channels,
      low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (a.val*L.channels+inner))*
      low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Fin.sum_univ_eq_sum_range (fun inner =>
        low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (a.val*L.channels+inner))*
        low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner))) L.channels]
    _ = _ := Fin.sum_univ_eq_sum_range (fun a => originalWeight L initial a*
      (∑ inner∈Finset.range L.channels,
        low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (a*L.channels+inner))*
        low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner)))) L.alpha

open DeterministicSpectralRegularisation NLABatchedCoreRhsBatchCache
open NLABatchedCoreSharedLowerProgram NLABatchedCoreSharedLowerExecution
variable {q R : ℕ}

theorem sharedLowerProgram_source_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode=0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (sharedLowerProgram K scheme) ticks s=some t ∧ Halted (sharedLowerProgram K scheme) t ∧
      t.pc=address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourceLower L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hc,hs,ht,hu,hm,hf,hi',hr⟩:=
    NLABatchedCoreSharedLowerCorrectness.sharedLowerProgram_correct K scheme hK hq L hMode s hpc hi v
  refine ⟨ticks,t,he,hh,hp,hc,hs,ht,?_,hm,hf,hi',hr⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLower_eq_sourceLower L s.memory col] at h

end NLABatchedCoreLowerSourceIdentity
