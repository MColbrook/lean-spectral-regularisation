module

public import SpectralRegularisation.Implementation.RootBatchReferenceFineSupportPartitionWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction

theorem published_pair_positions {n d p floor a b top h g:ℕ}{x:Fin (n-d)→ℂ}{i j:Fin (n-d)}
    {R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ} (I:PublishedWindow p floor a top x h i R mem)
    (J:PublishedWindow p floor b top x g j R mem) (depth:h≤g) (rep:Fin (n-d)) (active:rep∈I.rows)
    (fine:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j):
    ∃ pos:Fin J.cols.length→Fin I.rows.length,
      (∀ v,I.rows[(pos v).val]=J.cols[v.val]) ∧ Function.Injective pos ∧
      ∀ v, mem (J.colPtr+v.val)=((J.cols[v.val]).val:ℝ) ∧
        mem (I.invPtr+(J.cols[v.val]).val)=((pos v).val:ℝ):=by
  classical
  have one(v:Fin J.cols.length):∃ z:Fin I.rows.length,I.rows[z.val]=J.cols[v.val]:=by
    have eq:sourceKey (cellWidth g) (x J.cols[v.val])=sortedRankCell x g j:=(J.colKeys _).mp (List.getElem_mem _)
    have coarse:=ancestor_key depth (fine.trans eq.symm)
    have found:J.cols[v.val]∈I.rows:=(I.rowKeys _).mpr (coarse ▸ ((I.rowKeys _).mp active))
    obtain ⟨q,hq,hit⟩:=List.mem_iff_getElem.mp found
    exact ⟨⟨q,hq⟩,hit⟩
  let pos:=fun v=>Classical.choose (one v)
  have matchRow(v:Fin J.cols.length):I.rows[(pos v).val]=J.cols[v.val]:=Classical.choose_spec (one v)
  refine ⟨pos,matchRow,?_,?_⟩
  · intro v w equal
    have js:J.cols[v.val]=J.cols[w.val]:=(matchRow v).symm.trans ((congrArg (fun t:Fin I.rows.length=>I.rows[t.val]) equal).trans (matchRow w))
    exact J.uniqueC.get_inj_iff.mp js
  · intro v
    refine ⟨J.colWords v.val v.isLt,?_⟩
    rw [←matchRow v]
    exact I.inverse (pos v).val (pos v).isLt
end NLARootBatch.MomentGeometry
end
