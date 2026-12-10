module

public import SpectralRegularisation.Implementation.RootBatchReferenceRectangleListsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentActualIntegerRectangleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation

structure SpatialOrdinalRows {k:ℕ}(rows cols:List (Fin k))(s:MachineState):Prop where
  rowCount:s.indices 190481=rows.length
  colCount:s.indices 190483=cols.length
  rowLive:s.indices 190480+rows.length≤s.indices 31
  colLive:s.indices 190482+cols.length≤s.indices 31
  rowWords:StoredOrdinals rows (s.indices 190480) s.memory
  colWords:StoredOrdinals cols (s.indices 190482) s.memory

theorem SpatialOrdinalRows.of_lists {k h:ℕ}{x:Fin k→ℂ}{I:GridKey}{s:MachineState}
    (a:RectangleLists x h I s):SpatialOrdinalRows a.rows a.cols s:=by
  exact ⟨a.rowCount,a.colCount,by rw [a.adjacency];have:=a.live;omega,a.live.le,a.rowWords,a.colWords⟩

theorem SpatialOrdinalRows.transport {k:ℕ}{rows cols:List (Fin k)}{a f:MachineState}
    (s:SpatialOrdinalRows rows cols a)(grow:a.indices 31≤f.indices 31)
    (indices:∀i∈[190480,190481,190482,190483],f.indices i=a.indices i)
    (old:∀x,x<a.indices 31 → f.memory x=a.memory x):
    SpatialOrdinalRows rows cols f:=by
  refine ⟨(indices _ (by decide)).trans s.rowCount,(indices _ (by decide)).trans s.colCount,
    ?_,?_,?_,?_⟩
  · rw [indices _ (by decide)];exact s.rowLive.trans grow
  · rw [indices _ (by decide)];exact s.colLive.trans grow
  · rw [indices _ (by decide)]
    exact s.rowWords.transport (fun x _ hi=>old x (hi.trans_le s.rowLive))
  · rw [indices _ (by decide)]
    exact s.colWords.transport (fun x _ hi=>old x (hi.trans_le s.colLive))

theorem ordinal_width_bound {k:ℕ}(xs:List (Fin k))(nodup:xs.Nodup):xs.length≤k:=by
  classical
  have cover:xs.toFinset⊆(Finset.univ:Finset (Fin k)):=Finset.subset_univ _
  have count:=Finset.card_le_card cover
  simpa [List.toFinset_card_of_nodup nodup] using count
end NLARootBatch.MomentConstruction
end
