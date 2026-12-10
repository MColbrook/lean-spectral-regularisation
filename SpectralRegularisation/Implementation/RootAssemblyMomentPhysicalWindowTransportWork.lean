module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
def PublishedWindow.change_memory {n d p floor record top top' h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}
    {R:ℕ→ℕ→ℂ}{m m':ℕ→ℝ}(w:PublishedWindow p floor record top x h j R m)
    (growth:top≤top')(desc:∀i,i<12 → m' (record+i)=m (record+i))
    (storage:∀z,floor≤z → z<top → m' z=m z):
    PublishedWindow p floor record top' x h j R m':=by
  refine ⟨w.rows,w.cols,w.rowPtr,w.colPtr,w.invPtr,w.cp,w.bp,w.M,w.rowLow,w.colLow,w.invLow,w.invEnd.trans growth,
    w.uniqueR,w.uniqueC,w.rowKeys,w.colKeys,?_,?_,?_,w.packed.transport growth desc storage,w.accuracy⟩
  · exact w.rowWords.transport (fun z lo hi=>storage z (w.rowLow.trans lo) (hi.trans_le w.packed.rowLive))
  · exact w.colWords.transport (fun z lo hi=>storage z (w.colLow.trans lo) (hi.trans_le w.packed.colLive))
  intro i hi
  exact (storage _ (w.invLow.trans (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (w.rows[i]).isLt _) w.invEnd)).trans (w.inverse i hi)
end NLARootBatch.MomentConstruction
end
