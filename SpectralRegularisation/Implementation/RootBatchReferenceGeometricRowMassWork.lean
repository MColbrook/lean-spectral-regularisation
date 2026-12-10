module

public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedNeighborhoodMassWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFineSupportPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
theorem row_fine_mass {k g:ℕ}(x:Fin k→ℂ)(xs:List (Fin k))(distinct:xs.Nodup)
    (closed:∀i,i∈xs → ∀j,sourceKey (cellWidth g) (x i)=sourceKey (cellWidth g) (x j) → j∈xs)
    (ranges:∀j:Fin k,FirstCellRank x g j → ∃l u,LocatedRange x g (sortedRankCell x g j) l u):
    (∑ o:Fin xs.length,occupiedDegree x g ((spatialPermutation x g).symm xs[o.val]))≤xs.length:=by
  classical
  let lo:=fun o:Fin xs.length=>xs[o.val]
  let f:=fun o:Fin xs.length=>(spatialPermutation x g).symm (lo o)
  let key:=fun i:Fin k=>sourceKey (cellWidth g) (x i)
  have same(o:Fin xs.length):sortedRankCell x g (f o)=key (lo o):=by simp [sortedRankCell,f,key]
  have uniq:Function.Injective lo:=by intro i j eq;exact distinct.get_inj_iff.mp eq
  let active:=Finset.univ.filter (fun o=>FirstCellRank x g (f o))
  have first(o:Fin xs.length)(p:o∈active):FirstCellRank x g (f o):=(Finset.mem_filter.mp p).2
  have inj:Set.InjOn (fun o=>key (lo o)) (active:Set (Fin xs.length)):=by
    intro i hi j hj eq
    obtain ⟨l,u,ran⟩:=ranges (f i) (first i hi)
    have k:sortedRankCell x g (f j)=sortedRankCell x g (f i):=(same j).trans (eq.symm.trans (same i).symm)
    have rank:f i=f j:=Fin.ext ((first_rank_at_lower ran (f i) rfl (first i hi)).trans (first_rank_at_lower ran (f j) k (first j hj)).symm)
    exact uniq ((spatialPermutation x g).symm.injective rank)
  let cells:=xs.toFinset.image key
  have sub:active.image (fun o=>key (lo o))⊆cells:=by
    intro I hi;obtain ⟨o,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨lo o,List.mem_toFinset.mpr (List.getElem_mem _),rfl⟩
  have all(J:GridKey)(inC:J∈cells):
      Finset.univ.filter (fun i:Fin k=>key i=J)=xs.toFinset.filter (fun i=>key i=J):=by
    obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp inC
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    exact ⟨fun z=>⟨closed i (List.mem_toFinset.mp hi) j (eq.trans z.symm),z⟩,And.right⟩
  calc
    _=∑o∈active,sourceCellDegree x g (key (lo o)):=by simp [occupiedDegree,active,Finset.sum_filter,f,lo,same,sortedRankCell,key]
    _=∑I∈active.image (fun o=>key (lo o)),sourceCellDegree x g I:=(Finset.sum_image inj).symm
    _≤∑I∈cells,sourceCellDegree x g I:=Finset.sum_le_sum_of_subset sub
    _=∑I∈cells,(xs.toFinset.filter (fun i=>key i=I)).card:=by
      apply Finset.sum_congr rfl;intro I inC;unfold sourceCellDegree;rw [←all I inC]
    _=xs.toFinset.card:=(Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩)).symm
    _=xs.length:=List.toFinset_card_of_nodup distinct
end NLARootBatch.MomentGeometry
end
