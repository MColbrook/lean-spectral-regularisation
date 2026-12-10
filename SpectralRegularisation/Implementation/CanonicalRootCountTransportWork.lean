module

public import SpectralRegularisation.Implementation.DerivativeCommonCentreCanonicalWork
public import SpectralRegularisation.Implementation.RootOccurrenceAlignmentWork

@[expose] public section

/-! Transport actual multiplicity counts to any ghost Fin-factorization.
No root table, enumeration, separability or distinctness is a runtime input.
Reuses the checked SourceDerivative39 canonical enumeration/count interface
and ROOT's occurrence-permutation/cardinality theorem, with zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLACanonicalRootCountTransport
open Polynomial NLADerivativeCommonCentreCanonical NLAPolynomialRootOccurrenceFactor
open scoped BigOperators

theorem rootDiskCount_eq_factor_count (F : ℂ[X]) (m : ℕ) (hDegree : F.natDegree=m)
    (hMonic : F.Monic) (a : Fin m→ℂ) (hFactor : F=∏ i,(X-C (a i)))
    (Y : ℂ) (R : ℝ) :
    rootDiskCount F Y R=Nat.card {i : Fin m // ‖a i-Y‖≤R} := by
  subst m
  obtain ⟨e,hEnum⟩:=exists_root_occurrence_factorization F
  let b : Fin F.natDegree→ℂ:=fun i=>((e i : F.roots):ℂ)
  have hb : F=∏ i,(X-C (b i)) := by
    simpa only [hMonic.leadingCoeff,Polynomial.C_1,one_mul] using hEnum
  calc
    rootDiskCount F Y R=Nat.card {i : Fin F.natDegree // ‖b i-Y‖≤R} :=
      rootDiskCount_eq_enum_count F e Y R
    _=Nat.card {i : Fin F.natDegree // ‖a i-Y‖≤R} :=
      (NLARootOccurrenceAlignment.root_predicate_card_eq F b a hb hFactor
        (fun z=>‖z-Y‖≤R)).symm

theorem exists_fixed_derivative_label {α : Type*} (F : ℂ[X]) (m ell : ℕ)
    (hDegree : F.natDegree=m) (hMonic : F.Monic)
    (hHalf : m≤2*ell) (hlt : ell<m) (scale accuracy : ℝ)
    (hScale : 2*((m-ell:ℕ):ℝ)+2≤scale)
    (values : α→ℂ) (initial : List α)
    (hApprox : ∀ z : ℂ, ((Polynomial.derivative)^[ell] F).IsRoot z →
      ∃ i∈initial, ‖values i-z‖≤accuracy) :
    ∃ z : ℂ, ∃ i : α, i∈initial ∧
      ((Polynomial.derivative)^[ell] F).IsRoot z ∧ ‖values i-z‖≤accuracy ∧
      ∀ a : Fin m→ℂ, F=∏ j,(X-C (a j)) → ∀ Y : ℂ,∀ R : ℝ,0≤R →
        ell<Nat.card {j : Fin m // ‖a j-Y‖≤R} → ‖z-Y‖≤scale*R := by
  obtain ⟨z,hz,hCommon⟩:=source_common_derivative_centre F m ell hDegree hHalf hlt
  obtain ⟨i,hi,hMatch⟩:=hApprox z hz
  refine ⟨z,i,hi,hz,hMatch,?_⟩
  intro a ha Y R hR hCount
  have hCanonical : ell+1≤rootDiskCount F Y R := by
    rw [rootDiskCount_eq_factor_count F m hDegree hMonic a ha Y R]
    omega
  exact (hCommon Y R hCanonical).trans (mul_le_mul_of_nonneg_right hScale hR)

end NLACanonicalRootCountTransport
end
