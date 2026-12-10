module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLowIdentityWork
public import SpectralRegularisation.Implementation.RootBatchMomentGramColumnBoundWork
public import SpectralRegularisation.Implementation.RootAssemblyQRActualTriangularBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.TriangularPreparation
open scoped BigOperators Matrix.Norms.L2Operator
theorem restricted_gram_bound {n d:ℕ} (R:CMatrix n) (raw:ℕ→ℕ→ℂ) (agree:∀ i j:Fin n,raw i.val j.val=R i j)
    (cols:∀ j,‖(WithLp.toLp 2 (fun i=>R i j):EuclideanSpace ℂ (Fin n))‖≤4)
    (i j:Fin (n-d)):‖((tailMatrix d n raw)ᴴ * tailMatrix d n raw) i j‖≤16:=by
  let emb:Fin (n-d) ↪ Fin n :=
    ⟨fun x=>⟨d+x.val,by have:=x.isLt;omega⟩,fun x y h=>Fin.ext (by have ve:=congrArg Fin.val h;change d+x.val=d+y.val at ve;omega)⟩
  let T:=tailMatrix d n raw
  have atE(x y:Fin (n-d)):T x y=R (emb x) (emb y):=by
    exact agree (emb x) (emb y)
  have subsetCol(y:Fin (n-d)):‖(WithLp.toLp 2 (fun x=>T x y):EuclideanSpace ℂ (Fin (n-d)))‖≤4:=by
    let v:EuclideanSpace ℂ (Fin (n-d)):=WithLp.toLp 2 (fun x=>T x y)
    let w:EuclideanSpace ℂ (Fin n):=WithLp.toLp 2 (fun x=>R x (emb y))
    have sub:‖v‖^2≤‖w‖^2:=by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      change (∑ x:Fin (n-d),‖T x y‖^2)≤∑ x:Fin n,‖R x (emb y)‖^2
      simp only [atE]
      calc
        _ = ∑ x∈Finset.univ.map emb,‖R x (emb y)‖^2:=by rw [Finset.sum_map]
        _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>sq_nonneg _)
    have upper:‖w‖≤4:=cols (emb y)
    change ‖v‖≤4
    nlinarith only [sub,upper,norm_nonneg w,norm_nonneg v]
  exact gram_column_bound T subsetCol i j
end NLARootBatch.MomentConstruction
end
