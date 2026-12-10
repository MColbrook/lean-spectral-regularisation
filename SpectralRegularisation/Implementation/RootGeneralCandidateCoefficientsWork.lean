module

public import SpectralRegularisation.Implementation.RootGeneralCandidateNormBoundaryWork
public import SpectralRegularisation.Implementation.RootGeneralCandidatePhysicalWork

@[expose] public section

/-! The normalization allocation starts after both actual paired cofactor
tables. Transport those words to the normalization endpoint and identify
the live addresses of the computed positive column divisors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidateMatrixPrefix
  NLASourceDiagonalisationAccuracy NLAResolventVectorAlgebra

structure Coefficients {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (a : MachineState) : Prop where
  right : ∀ k j,rawMatrix a.memory (a.indices 113711) r n k j=
    (rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (C.rightCol j)
  left : ∀ j k,rawMatrix a.memory (a.indices 113712) n s j k=
    (leftSmall D.eigenvals (z j) D.Q D.F D.S).adjugate (C.leftRow j) k
  right_live : a.indices 113711+2*r*n ≤ a.indices 31
  left_live : a.indices 113712+2*n*s ≤ a.indices 31
  factors_live : a.indices 91090+2*n ≤ a.indices 31

theorem normalized_coefficients {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    {raw a : MachineState} {C : Choices D z} {p : Selected D z}
    (same : SameSelection C p) (h : NormalizedResult n r s raw a D z C)
    (hr : ∀ k j,rawMatrix raw.memory (raw.indices 113711) r n k j=
      (rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (p.rc j))
    (hl : ∀ j k,rawMatrix raw.memory (raw.indices 113712) n s j k=
      (leftSmall D.eigenvals (z j) D.Q D.F D.S).adjugate (p.lr j) k)
    (hrb : raw.indices 113711+2*r*n ≤ raw.indices 31)
    (hlb : raw.indices 113712+2*n*s ≤ raw.indices 31) : Coefficients C a := by
  have hiR:=h.indices 113711 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (by decide) (by decide) (by decide) (by decide)
  have hiL:=h.indices 113712 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (by decide) (by decide) (by decide) (by decide)
  have hp : NLAFFTClientStoredCandidatePrefix.Prefix (raw.indices 31) raw a :=
    fun x hx=>h.memory x (Or.inl hx)
  have grow : raw.indices 31 ≤ a.indices 31 := by
    rw [h.frontier,h.end_pointer]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hiR,rawMatrix_prefix _ _ _ _ raw a hp hrb,same.rc]
    exact hr
  · rw [hiL,rawMatrix_prefix _ _ _ _ raw a hp hlb,same.lr]
    exact hl
  · rw [hiR]
    exact hrb.trans grow
  · rw [hiL]
    exact hlb.trans grow
  · rw [h.frontier,h.factor_pointer,h.end_pointer]
end NLARootGeneralCandidate
end
