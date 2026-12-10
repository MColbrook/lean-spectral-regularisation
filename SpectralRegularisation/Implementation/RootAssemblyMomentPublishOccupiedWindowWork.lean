module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCacheWindowFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexedWindowLengthsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

def buildWindowCost (k b rows cols:ℕ):ℕ:=indexedWindowClock k rows cols+1+cacheCellClock k b rows cols

theorem publish_occupied_window (side:Bool){n d p floor h start:ℕ}(x:Fin (n-d)→ℂ)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)
    (norm:∀i,‖x i‖≤2)(ready:WindowReady x h start (sortedRankCell x h j) a)(first:FirstCellRank x h j)(rank:a.indices 190521=j.val)
    (R:ℕ→ℕ→ℂ)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (stride:a.indices 187462=n-d)(n2:2≤n)(bits:a.indices 187463=momentPackingBits n p)
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (slot:recordOf side a+12≤floor)(arena:floor≤a.indices 31):
    ∃ t f,execute (buildWindowGram side) t a=some f ∧ Halted (buildWindowGram side) f ∧
      t≤buildWindowCost (n-d) (momentPackingBits n p) (canonicalRows x h j) (canonicalCols x h j) ∧
      Nonempty (PublishedWindow p floor (recordOf side a) (f.indices 31) x h j R f.memory) ∧
      f.indices 31=a.indices 31+spatialCellSpace (n-d) (canonicalRows x h j) (canonicalCols x h j) ∧
      (∀z,z<a.indices 31 → z<recordOf side a ∨ recordOf side a+12≤z → f.memory z=a.memory z) ∧
      f.indices 190521=j.val ∧ (∀i∈sweepInts,f.indices i=a.indices i) ∧ ∀i∈sweepReals,f.registers i=a.registers i:=by
  obtain ⟨t,f,w,M,cp,bp,ex,hh,paid,packed,accuracy,front,memory,rp,clp,inv,ix,re⟩:=
    build_window_gram_frame side x h start j a pc norm ready first rank R bank stride n2 bits shift radix slot arena
  have lens:=indexed_window_lengths w
  have written:PublishedWindow p floor (recordOf side a) (f.indices 31) x h j R f.memory:=
    ⟨w.rows,w.cols,_,_,_,cp,bp,M,by rw [rp];exact arena,by rw [clp];omega,by rw [inv];omega,
     w.mapLive,w.rowUnique,w.colUnique,w.rowKeys,w.colKeys,w.storage.rowWords,w.storage.colWords,w.inverse,packed,accuracy⟩
  refine ⟨t,f,ex,hh,?_,⟨written⟩,?_,memory,w.first,ix,re⟩
  · rw [←lens.1,←lens.2];exact paid
  · rw [←lens.1,←lens.2];exact front
end NLARootBatch.MomentConstruction
end
