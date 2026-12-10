module

public import SpectralRegularisation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open Matrix NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLAResolventTrueVectors NLAResolventVectorAccuracy

theorem resolvent_adjoint {n : ℕ} (nodes : Fin n→ℂ) (z : ℂ) :
    (NLAResolventVectorAlgebra.resolvent nodes z)ᴴ=NLAResolventVectorAlgebra.resolvent (fun j=>star (nodes j)) (star z) :=by
  ext i j
  by_cases eq : i=j
  · subst j;simp [NLAResolventVectorAlgebra.resolvent,Matrix.conjTranspose_apply]
  · simp [NLAResolventVectorAlgebra.resolvent,Matrix.conjTranspose_apply,Matrix.diagonal_apply,eq,Ne.symm eq]

theorem diagonal_resolvent_cancel {n : ℕ} (nodes : Fin n→ℂ) (z : ℂ) (d : Fin n→ℝ) (pos : ∀ i,0<d i) :
    Matrix.diagonal (fun j=>(d j:ℂ))*(NLAResolventVectorAlgebra.resolvent nodes z*Matrix.diagonal (fun j=>(d j:ℂ)⁻¹))=NLAResolventVectorAlgebra.resolvent nodes z :=by
  unfold NLAResolventVectorAlgebra.resolvent
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1;funext i
  have nz : (d i:ℂ)≠0:=by exact_mod_cast (pos i).ne'
  change (d i:ℂ)*((z-nodes i)⁻¹*(d i:ℂ)⁻¹)=(z-nodes i)⁻¹
  field_simp [nz]

/-- The selected compact left cofactor row is conjugated, just as the
target and nodes are. Positive column normalization of the left basis
is canceled by the inverse normalization of the original S rows. -/
theorem scaled_left_selected_direction {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin s)
    (d : Fin n→ℝ) (pos : ∀ i,0<d i) :
    let c:=adjugateRow (leftSmall D.eigenvals z D.Q D.F D.S) j
    let basis:=D.W₀ᴴ*Matrix.diagonal (fun t=>(d t:ℂ))
    let A:=Matrix.diagonal (fun t=>(d t:ℂ)⁻¹)*D.S
    basis*(NLAResolventVectorAlgebra.resolvent (fun t=>star (D.eigenvals t)) (star z)*A*cᴴ)=(sourceLeft D z j)ᴴ :=by
  intro c basis A
  let R:=NLAResolventVectorAlgebra.resolvent (fun t=>star (D.eigenvals t)) (star z)
  let M:=Matrix.diagonal (fun t=>(d t:ℂ))
  let I:=Matrix.diagonal (fun t=>(d t:ℂ)⁻¹)
  have cancel : M*(R*I)=R:=diagonal_resolvent_cancel _ _ d pos
  change (D.W₀ᴴ*M)*(R*(I*D.S)*cᴴ)=(((c*D.Sᴴ)*NLAResolventVectorAlgebra.resolvent D.eigenvals z)*D.W₀)ᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,resolvent_adjoint]
  calc
    _ = D.W₀ᴴ*((M*(R*I))*(D.S*cᴴ)):=by simp only [Matrix.mul_assoc]
    _ = _:=by rw [cancel]
end NLARootBatch.Packed
end
