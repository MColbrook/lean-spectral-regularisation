module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorAlgebraWork

@[expose] public section

/-! The exact real flat words give the actual one-column Gram matrix.
This theorem is kept in its own single namespace for explicit public and
axiom reporting. Its statement and proof retain the checked algebra. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVector
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionEuclidean Matrix
open scoped BigOperators

theorem Result.one_column_Gram {initial final : MachineState} (h : Result initial final) :
    (Matrix.conjTranspose (Matrix.of (fun (i : Fin (initial.indices 0)) (_ : Fin 1) => q initial final i)))*
      Matrix.of (fun (i : Fin (initial.indices 0)) (_ : Fin 1) => q initial final i)=
        Matrix.diagonal (fun _ : Fin 1 => ((gamma initial final:ℝ):ℂ)) := by
  have hw (i : Fin (initial.indices 0)) : q initial final i=((1/final.registers 106150:ℝ):ℂ) := by
    change readComplex final.memory (final.indices 91092) (1*i.val)=_
    simpa only [one_mul,Complex.ofReal_div,Complex.ofReal_one] using h.words i
  ext i j
  have hij : i=j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,hw,←starRingEnd_apply,
    Complex.conj_ofReal,Matrix.diagonal_apply_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [h.gram_formula]
  push_cast
  ring

end NLARootSeedFlatVector
end
