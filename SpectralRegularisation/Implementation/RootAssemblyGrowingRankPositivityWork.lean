module

public import SpectralRegularisation.Implementation.RootBatchPhysicalHistoryPencilWork
public import SpectralRegularisation.Implementation.RootBatchStarterSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix Polynomial DeterministicSpectralRegularisation NLAResolventTrueVectors
open scoped BigOperators

theorem source_perturbation_ne_zero {n r l:ℕ} (D:SourceData n r l):D.Q*D.F*D.Sᴴ≠0:=by
  intro h
  have eq:D.B=D.X₀*diagonal D.eigenvals*D.W₀:=by rw [D.matrix,h,add_zero]
  have ch:D.B.charpoly=(diagonal D.eigenvals).charpoly:=by rw [eq];exact NLARootFirstIndividualPencil.conjugate_charpoly _ _ _ D.inverse
  have hn:=D.dimension
  let i:Fin n:=⟨0,by omega⟩
  have zero:D.B.charpoly.eval (D.eigenvals i)=0:=by
    rw [ch,Matrix.charpoly_diagonal,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [D.factor,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at zero
  obtain ⟨j,_,z⟩:=zero
  have e:D.eigenvals i=D.μ j:=sub_eq_zero.mp (by simpa using z)
  exact D.away j i e.symm

theorem source_ranks_positive {n r l:ℕ} (D:SourceData n r l):0<r ∧ 0<l:=by
  constructor
  · by_contra! hr
    have e:r=0:=by omega
    subst r
    apply source_perturbation_ne_zero D
    ext i j;simp [Matrix.mul_apply]
  · by_contra! hl
    have e:l=0:=by omega
    subst l
    apply source_perturbation_ne_zero D
    ext i j;simp [Matrix.mul_apply]
end NLARootBatch.FactoredPerturbation
end
