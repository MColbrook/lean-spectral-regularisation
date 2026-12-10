module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilDataWork
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

@[expose] public section

/-! Attributed matrix characteristic-polynomial glue. The standard mathlib
charpoly multiplication-commutation,monicity,dimension and monic-difference
lemmas are reused directly; no characteristic coefficient is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation Matrix

theorem conjugate_charpoly {n : ℕ} (X W M : CMatrix n) (hWX : W*X=1) :
    (X*M*W).charpoly=M.charpoly := by
  calc
    (X*M*W).charpoly=(W*(X*M)).charpoly:=Matrix.charpoly_mul_comm _ _
    _=M.charpoly:=by rw [←Matrix.mul_assoc,hWX,Matrix.one_mul]

theorem width_zero_matrix (n lambda K L R : ℕ) (memory : ℕ → ℝ) :
    NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix n 0 lambda K L R memory=
      Matrix.diagonal (NLAFFTClientReferenceCauchyPencilCharpolyValues.lambdaVector n lambda memory) := by
  ext i j
  simp [NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix,
    NLAReferenceCauchyPencilCharpoly.updatedMatrix]

theorem reference_charpoly {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {s : MachineState}
    (h : NLARootLiteralFirstSelection.Reference n A delta p s) :
    P n s=(Matrix.diagonal (NLARootLiteralFirstSelection.nodes n s)).charpoly := by
  change (NLARootLiteralFirstSelection.matrix n s 120001).charpoly=_
  rw [h.diagonalization]
  exact conjugate_charpoly _ _ _ h.inverse.2

theorem p_properties (n : ℕ) (s : MachineState) :
    (P n s).Monic ∧ (P n s).natDegree=n := by
  refine ⟨Matrix.charpoly_monic _,?_⟩
  simpa only [P,Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim (B n s)

theorem q_degree (n : ℕ) (s : MachineState) (hn : 0<n) : (Q n s).natDegree < n := by
  have hp : Polynomial.IsMonicOfDegree (P n s) n:=
    ⟨(p_properties n s).2,(p_properties n s).1⟩
  have hq : Polynomial.IsMonicOfDegree (B n s+F n s).charpoly n:=by
    refine ⟨?_,Matrix.charpoly_monic _⟩
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim (B n s+F n s)
  exact Polynomial.IsMonicOfDegree.natDegree_sub_lt (Nat.ne_of_gt hn) hp hq

end NLARootFirstIndividualPencil
end

