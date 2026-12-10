module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCachePhysicalWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

structure PublishedWindow {n d:ℕ}(p floor record top:ℕ)(x:Fin (n-d)→ℂ)(h:ℕ)(j:Fin (n-d))
    (R:ℕ→ℕ→ℂ)(mem:ℕ→ℝ) where
  rows:List (Fin (n-d))
  cols:List (Fin (n-d))
  rowPtr:ℕ
  colPtr:ℕ
  invPtr:ℕ
  cp:Bool→ℕ
  bp:Bool→ℕ
  M:Bool→ℕ→ℕ→ℝ
  rowLow:floor≤rowPtr
  colLow:floor≤colPtr
  invLow:floor ≤ invPtr
  invEnd:invPtr+(n-d)≤top
  uniqueR:rows.Nodup
  uniqueC:cols.Nodup
  rowKeys:∀i,i∈rows ↔ sourceKey (cellWidth h) (x i)∈neighbors 40 (sortedRankCell x h j)
  colKeys:∀i,i∈cols ↔ sourceKey (cellWidth h) (x i)=sortedRankCell x h j
  rowWords:StoredOrdinals rows rowPtr mem
  colWords:StoredOrdinals cols colPtr mem
  inverse:StoredInverse rows invPtr mem
  packed:SavedGramCell record floor top n (momentPackingBits n p) rows.length cols.length rowPtr colPtr invPtr cp bp M mem
  accuracy:∀(i:Fin rows.length)(z:Fin cols.length),‖32*(⟨M false i z,M true i z⟩:ℂ)-
    ((tailMatrix d n R)ᴴ*tailMatrix d n R) (rows.get i) (cols.get z)‖≤2*((2:ℝ)^p)⁻¹

theorem PublishedWindow.transport {n d p floor record top top' h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}
    {R:ℕ→ℕ→ℂ}{m m':ℕ→ℝ}(w:PublishedWindow p floor record top x h j R m)
    (growth:top≤top')(desc:∀i,i<12 → m' (record+i)=m (record+i))
    (storage:∀z,floor≤z → z<top → m' z=m z):
    Nonempty (PublishedWindow p floor record top' x h j R m'):=by
  refine ⟨⟨w.rows,w.cols,w.rowPtr,w.colPtr,w.invPtr,w.cp,w.bp,w.M,w.rowLow,w.colLow,w.invLow,w.invEnd.trans growth,
    w.uniqueR,w.uniqueC,w.rowKeys,w.colKeys,?_,?_,?_,w.packed.transport growth desc storage,w.accuracy⟩⟩
  · exact w.rowWords.transport (fun z lo hi=>storage z (w.rowLow.trans lo) (hi.trans_le w.packed.rowLive))
  · exact w.colWords.transport (fun z lo hi=>storage z (w.colLow.trans lo) (hi.trans_le w.packed.colLive))
  intro i hi
  exact (storage _ (w.invLow.trans (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (w.rows[i]).isLt _) w.invEnd)).trans (w.inverse i hi)
end NLARootBatch.MomentConstruction
end
