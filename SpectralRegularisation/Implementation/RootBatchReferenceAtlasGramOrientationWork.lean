module

public import SpectralRegularisation.Implementation.RootBatchReferenceNearColumnIdentityWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWeightedGramCompletionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped BigOperators
open NLALocalIterationMixedMomentContraction
def gramVectorPair {k:ℕ}(G:Matrix (Fin k) (Fin k) ℂ)(X Y:Fin k→ℂ):ℂ:=∑i,∑j,star (X i)*G i j*Y j
theorem gram_vector_pair {m k d:ℕ}(R:Matrix (Fin k) (Fin d) ℂ)(F:Fin d→Fin m→ℂ)(i j:Fin m):
    gramMoment R F i j=gramVectorPair (Rᴴ*R) (fun t=>F t i) (fun t=>F t j):=by
  classical
  unfold gramMoment transformedFeature gramVectorPair
  simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum,Matrix.mul_apply,Matrix.conjTranspose_apply]
  let f (a:Fin k)(u v:Fin d):ℂ:=star (F u i)*star (R a u)*(R a v*F v j)
  change (∑a,∑v,∑u,f a u v)=_
  calc
    _ = ∑a,∑u,∑v,f a u v := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑u,∑a,∑v,f a u v := Finset.sum_comm
    _ = ∑u,∑v,∑a,f a u v := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl;intro u _
      apply Finset.sum_congr rfl;intro v _
      apply Finset.sum_congr rfl;intro a _
      dsimp [f];ring
theorem gram_vector_pair_swap {k:ℕ}(G:Matrix (Fin k) (Fin k) ℂ)(herm:G.IsHermitian)(X Y:Fin k→ℂ):
    star (gramVectorPair G X Y)=gramVectorPair G Y X:=by
  classical
  unfold gramVectorPair
  simp only [star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have hh:star (G j i)=G i j:=congrFun (congrFun herm i) j
  rw [hh];ring
theorem gram_vector_near {k:ℕ}(G:Matrix (Fin k) (Fin k) ℂ)(j:Fin k)(Y:Fin k→ℂ):
    gramVectorPair G (fun i=>if i=j then 1 else 0) Y=∑v,G j v*Y v:=by
  classical
  unfold gramVectorPair
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne;simp [ne]
  · simp
theorem gram_vector_diagonal {k:ℕ}(G:Matrix (Fin k) (Fin k) ℂ)(j:Fin k):
    gramVectorPair G (fun i=>if i=j then 1 else 0) (fun i=>if i=j then 1 else 0)=G j j:=by
  classical
  rw [gram_vector_near]
  simp
end NLARootBatch.MomentGeometry
end
