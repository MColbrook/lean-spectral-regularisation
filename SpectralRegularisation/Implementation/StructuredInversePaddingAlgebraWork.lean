module

public import SpectralRegularisation.Implementation.IdentityPaddingRefinementWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSNodeModelWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingAlgebra
open Matrix DeterministicSpectralRegularisation NLAFixedRankMatrixRecursion
  NLAIdentityPaddingRefinement NLAMatrixPaddingMemory
open scoped ComplexOrder

/-- Identity padding preserves positivity; no positive-pivot or inverse witness
is added to the ordinary input promises. -/
theorem paddedIdentity_posDef (n N : ℕ) (hN : n ≤ N) (A : CMatrix n) (hA : A.PosDef) :
    (paddedIdentity n N hN A).PosDef := by
  letI := hA.isUnit.invertible
  have hOne : (1 : CMatrix (N-n)).PosSemidef := Matrix.PosDef.one.posSemidef
  have hBlock : (fromBlocks A (0 : Matrix (Fin n) (Fin (N-n)) ℂ) 0 (1 : CMatrix (N-n))).PosSemidef := by
    have h := (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix (Fin n) (Fin (N-n)) ℂ)
      (1 : CMatrix (N-n)) hA).mpr (by simpa using hOne)
    simpa using h
  have hPad := hBlock.submatrix (paddingEquiv n N hN).symm
  change (paddedIdentity n N hN A).PosSemidef at hPad
  exact hPad.posDef_iff_isUnit.mpr (paddedIdentity_isUnit n N hN A hA.isUnit)

/-- Source auxiliary nodes have norm below13. A fixed17 offset therefore
separates every newly appended real node without a norm/floor machine opcode. -/
def sumNodes (n extra : ℕ) (nodes : Fin n → ℂ) : Fin n ⊕ Fin extra → ℂ :=
  Sum.elim nodes (fun j => ((17+n+j.val:ℕ):ℂ))

theorem sumNodes_injective (n extra : ℕ) (nodes : Fin n → ℂ)
    (hInjective : Function.Injective nodes) (hBound : ∀ i, ‖nodes i‖ ≤ 16) :
    Function.Injective (sumNodes n extra nodes) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (hInjective h)
  · have hRe := congrArg Complex.re h
    change (nodes i).re=(((17+n+j.val:ℕ):ℂ)).re at hRe
    simp only [Complex.natCast_re] at hRe
    have hLe := Complex.re_le_norm (nodes i)
    have hGe : (17:ℝ) ≤ ((17+n+j.val:ℕ):ℝ) := by exact_mod_cast (by omega : 17 ≤ 17+n+j.val)
    have hb := hBound i
    linarith
  · have hRe := congrArg Complex.re h
    change (((17+n+i.val:ℕ):ℂ)).re=(nodes j).re at hRe
    simp only [Complex.natCast_re] at hRe
    have hLe := Complex.re_le_norm (nodes j)
    have hGe : (17:ℝ) ≤ ((17+n+i.val:ℕ):ℝ) := by exact_mod_cast (by omega : 17 ≤ 17+n+i.val)
    have hb := hBound j
    linarith
  · change ((17+n+i.val:ℕ):ℂ)=((17+n+j.val:ℕ):ℂ) at h
    have hNat : 17+n+i.val=17+n+j.val := by exact_mod_cast h
    exact congrArg Sum.inr (Fin.ext (by omega))

def extendedNodes (n N : ℕ) (hN : n ≤ N) (nodes : Fin n → ℂ) : Fin N → ℂ :=
  sumNodes n (N-n) nodes ∘ (paddingEquiv n N hN).symm

theorem extendedNodes_injective (n N : ℕ) (hN : n ≤ N) (nodes : Fin n → ℂ)
    (hInjective : Function.Injective nodes) (hBound : ∀ i, ‖nodes i‖ ≤ 16) :
    Function.Injective (extendedNodes n N hN nodes) :=
  (sumNodes_injective n (N-n) nodes hInjective hBound).comp (paddingEquiv n N hN).symm.injective

theorem extendedNodes_old (n N : ℕ) (hN : n ≤ N) (nodes : Fin n → ℂ) (i : Fin n) :
    extendedNodes n N hN nodes (paddingEquiv n N hN (.inl i))=nodes i := by
  simp [extendedNodes,sumNodes]

theorem extendedNodes_new (n N : ℕ) (hN : n ≤ N) (nodes : Fin n → ℂ) (i : Fin (N-n)) :
    extendedNodes n N hN nodes (paddingEquiv n N hN (.inr i))=((17+n+i.val:ℕ):ℂ) := by
  simp [extendedNodes,sumNodes]

end NLAStructuredInversePaddingAlgebra

