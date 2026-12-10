module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction

def cachedWindowCopy {n d p floor record top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m m':ℕ→ℝ}
    (w:PublishedWindow p floor record top x h j R m) (header:record+12≤top)
    (pre:∀ z,z<top → m' z=m z):PublishedWindow p floor record top x h j R m':=by
  have desc (i:ℕ)(lt:i<12):m' (record+i)=m (record+i):=pre _ (by omega)
  exact {w with
    rowWords:=w.rowWords.transport (fun z _ lt=>pre z (lt.trans_le w.packed.rowLive))
    colWords:=w.colWords.transport (fun z _ lt=>pre z (lt.trans_le w.packed.colLive))
    inverse:=by intro i below;exact (pre _ (by have:=w.rows[i].isLt;have:=w.invEnd;omega)).trans (w.inverse i below)
    packed:=w.packed.transport le_rfl desc (fun z _ lt=>pre z lt)}

@[simp] theorem cached_window_copy_cols {n d p floor record top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m m':ℕ→ℝ}
    (w:PublishedWindow p floor record top x h j R m) (head:record+12≤top) (pre:∀ z,z<top → m' z=m z):
    (cachedWindowCopy w head pre).cols=w.cols:=rfl
end NLARootBatch.MomentGeometry
end
