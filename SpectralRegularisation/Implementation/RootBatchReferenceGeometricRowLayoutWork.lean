module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorRowLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def trueTaylorPair {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)(g h:ℕ)(j i:Fin k)(b v:Fin (r*s)):ℂ:=
  ∑y,∑ t,star (cellFeature x U g (sortedRankCell x g j) (splitTaylor b).1 (splitTaylor b).2.val y)*G y t*
    cellFeature x U h (sortedRankCell x h i) (splitTaylor v).1 (splitTaylor v).2.val t
def geometricRowLayout {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)
    (h g:ℕ)(i:Fin k)(xs:List (Fin k))(distinct:xs.Nodup)(top ptr A D:ℕ)(mem:ℕ→ℝ)(eps:ℝ)
    (row:(g+1)*k*(r*s)≤D)(col:(h*k+i.val)*(r*s)+r*s≤D):TaylorRowLayout xs.length (r*s) where
  ptr:=ptr
  base:=A
  stride:=D
  k:=k
  fineLevel:=g
  coarseLevel:=h
  coarseRank:=i.val
  fine o:=(spatialPermutation x g).symm xs[o.val]
  unique:=by
    intro a b eq
    have e:xs[a.val]=xs[b.val]:=(spatialPermutation x g).symm.injective eq
    exact distinct.get_inj_iff.mp e
  rowFits:=by
    intro o
    let j:Fin k:=(spatialPermutation x g).symm xs[o.val]
    have index:g*k+j.val+1≤(g+1)*k:=by have:=j.isLt;rw [Nat.add_mul,Nat.one_mul];omega
    have v:=Nat.mul_le_mul_right (r*s) index
    rw [Nat.add_mul,Nat.one_mul] at v
    exact v.trans row
  colFits:=col
  enabled o:=mem (ptr+2*o.val)=1
  fee o:=(if mem (ptr+2*o.val)=0 then 35 else coarseMemberCost top k (r*s) (occupiedDegree x g ((spatialPermutation x g).symm xs[o.val])))+5
  moment o:=trueTaylorPair x U G g h ((spatialPermutation x g).symm xs[o.val]) i
  error:=128*(k:ℝ)^2*eps
end NLARootBatch.MomentGeometry
end
