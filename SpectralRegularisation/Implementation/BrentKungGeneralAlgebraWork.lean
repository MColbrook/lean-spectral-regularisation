module

public import SpectralRegularisation.Implementation.BrentKungGeneralProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralAlgebra
open Polynomial NLABrentKungRawSaturationAlgebra NLABrentKungTraceFunctional

theorem exists_computed_roots (W v : Polynomial ℂ) (hW : W ≠ 0) :
    ∃ roots : Fin (computedModulus W v).natDegree → ℂ,
      computedModulus W v=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) := by
  have hM:=computedModulus_monic W v hW
  obtain ⟨roots,hRoots⟩:=NLARootConfiguration.exists_monic_root_factorization
    (computedModulus W v) hM rfl
  refine ⟨roots,hRoots,?_⟩
  intro j
  apply NLABrentKungRepresentativeAlgebra.denominator_nonzero (computedModulus W v) v
    (NLABrentKungModularInverse.bezoutInverse _ _ (computedModulus_coprime W v hW))
    (NLABrentKungModularInverse.bezoutInverse_relation _ _ (computedModulus_coprime W v hW))
  rw [hRoots]
  exact NLABrentKungRepresentativeAlgebra.rootPolynomial_isRoot roots j

theorem rootPolynomial_empty {e : ℕ} (roots : Fin e → ℂ) (he : e=0) :
    rootPolynomial roots=1 := by
  subst e
  simp [rootPolynomial]

theorem common_flag_cases (p : Prop) [Decidable p] (n : ℕ) (h : n=(if p then 1 else 0)) : n=0 ∨ n=1 := by
  classical
  split_ifs at h <;> omega

end NLABrentKungGeneralAlgebra
end
