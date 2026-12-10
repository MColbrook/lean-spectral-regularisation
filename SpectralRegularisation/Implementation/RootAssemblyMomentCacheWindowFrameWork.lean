module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCachePhysicalWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentCachedCellSourcePortsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexedSpatialWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentEveryCachedCellTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator
def sweepInts : List ℕ := [187460,187461,187462,187463,190345,190365,190425,190490,190491,190492,190520,190522,190523,190524]
def sweepReals : List ℕ := [187464,187465,187466,190368]

theorem build_window_gram_frame (side:Bool){n d p floor:ℕ}(x:Fin (n-d)→ℂ)(h start:ℕ)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)
    (norm:∀i,‖x i‖≤2)(ready:WindowReady x h start (sortedRankCell x h j) a)(first:FirstCellRank x h j)(rank:a.indices 190521=j.val)
    (R:ℕ→ℕ→ℂ)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (stride:a.indices 187462=n-d)(n2:2≤n)(bits:a.indices 187463=momentPackingBits n p)
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (slot:recordOf side a+12≤floor)(arena:floor≤a.indices 31):
    let b:=momentPackingBits n p
    ∃(t:ℕ)(f:MachineState)(book:IndexedWindow x h j f)(M:Bool→ℕ→ℕ→ℝ)(cp bp:Bool→ℕ),
      execute (buildWindowGram side) t a=some f ∧ Halted (buildWindowGram side) f ∧
      t≤ indexedWindowClock (n-d) book.rows.length book.cols.length+1+cacheCellClock (n-d) b book.rows.length book.cols.length ∧
      SavedGramCell (recordOf side a) floor (f.indices 31) n b book.rows.length book.cols.length
        (f.indices 190480) (f.indices 190482) (f.indices 191000) cp bp M f.memory ∧
      (∀ (i:Fin book.rows.length)(j:Fin book.cols.length),‖32*(⟨M false i j,M true i j⟩:ℂ)-
         ((tailMatrix d n R)ᴴ*tailMatrix d n R) (book.rows.get i) (book.cols.get j)‖≤2*((2:ℝ)^p)⁻¹) ∧
      f.indices 31=a.indices 31+spatialCellSpace (n-d) book.rows.length book.cols.length ∧
      (∀z,z<a.indices 31 → z<recordOf side a ∨ recordOf side a+12≤z → f.memory z=a.memory z) ∧
      f.indices 190480=a.indices 31 ∧ f.indices 190482=a.indices 31+book.rows.length ∧ f.indices 191000=a.indices 31+book.rows.length+book.cols.length ∧
      (∀i∈sweepInts,f.indices i=a.indices i) ∧ ∀i∈sweepReals,f.registers i=a.registers i:=by
  intro b
  obtain ⟨u,g,win,ex,hg,cost,rowPtr,colPtr,invPtr,front,old,ix,rr⟩:=make_indexed_window x h start j a pc norm ready first
  let g0:MachineState:={g with pc:=0}
  have grow:a.indices 31≤g0.indices 31:=by change a.indices 31≤g.indices 31;rw [front];omega
  have ck(i:ℕ)(w:windowIndexKept i)(book:i∉windowBookFields)(v:inverseIndexKept i)(o:i∉[191004,191000,31,180012,181220,183048]):
      g0.indices i=a.indices i:=ix i w book v o
  have bp0:g0.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact ck _ (by decide) (by decide) (by decide) (by decide)
  have src:IntegerGramBank n d p R (g0.indices (mantissaPort side)) g0:=by rw [bp0];exact bank.copy grow old
  have ord:recordOf side g0=recordOf side a:=by
    unfold recordOf
    rw [ck (gramDirectoryPort side) (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide),
      ck 190522 (by decide) (by decide) (by decide) (by decide),ck 190345 (by decide) (by decide) (by decide) (by decide)]
    change _+12*(_+g.indices 190521)=_;rw [win.first,rank];rfl
  have rwrd(i:Fin win.rows.length):g0.memory (g0.indices 190480+i.val)=((win.rows.get i).val:ℝ):=win.storage.rowWords i.val i.isLt
  have cwrd(i:Fin win.cols.length):g0.memory (g0.indices 190482+i.val)=((win.cols.get i).val:ℝ):=win.storage.colWords i.val i.isLt
  obtain ⟨v,f,M,cp,bp,cache,hf,bill,saved,acc,growth,invLive,frame,idx,reg⟩:=
    cache_spatial_gram_cell side g0 rfl R win.rows.get win.cols.get src
      ((ck _ (by decide) (by decide) (by decide) (by decide)).trans stride) win.storage.rowCount win.storage.colCount
      win.storage.rowLive win.storage.colLive (by have:=win.mapLive;change g.indices 191000≤g.indices 31;omega) rwrd cwrd
      n2 ((ordinal_width_bound win.cols win.colUnique).trans (Nat.sub_le n d))
      ((ck _ (by decide) (by decide) (by decide) (by decide)).trans bits)
      ((rr _ (by decide) (by decide)).trans shift) ((rr _ (by decide) (by decide)).trans radix)
      (ord.symm ▸ slot) (arena.trans grow)
  let out:=relocateState makeIndexedWindow.length f
  have same(i:ℕ)(lo:190000≤ i)(no:i∉[190527,190528,190529]):out.indices i=g.indices i:=by
    apply idx _ (by omega);simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no ⊢;omega
  have qf:g.indices 31≤out.indices 31:=by change g.indices 31≤f.indices 31;rw [growth];change g.indices 31≤g.indices 31+_+_;omega
  have preserve(z:ℕ)(lo:a.indices 31≤z)(hi:z<g.indices 31):out.memory z=g.memory z:=
    frame z hi (Or.inr ((ord.symm ▸ slot).trans (arena.trans lo)))
  have sw:SpatialOrdinalRows win.rows win.cols out:=by
    refine ⟨(same _ (by decide) (by decide)).trans win.storage.rowCount,(same _ (by decide) (by decide)).trans win.storage.colCount,?_,?_,?_,?_⟩
    · rw [same _ (by decide) (by decide)];exact win.storage.rowLive.trans qf
    · rw [same _ (by decide) (by decide)];exact win.storage.colLive.trans qf
    · rw [same _ (by decide) (by decide)];exact win.storage.rowWords.transport (fun z lo hi=>preserve z (rowPtr ▸ lo) (hi.trans_le win.storage.rowLive))
    · rw [same _ (by decide) (by decide)];exact win.storage.colWords.transport (fun z lo hi=>preserve z (by rw [colPtr] at lo;omega) (hi.trans_le win.storage.colLive))
  have inverse:StoredInverse win.rows (out.indices 191000) out.memory:=by
    rw [same _ (by decide) (by decide)];intro i ih
    have bound:= (win.rows[i]).isLt
    apply (preserve _ (by rw [invPtr];omega) (by have:=win.mapLive;omega)).trans (win.inverse i ih)
  let book:IndexedWindow x h j out:=⟨win.rows,win.cols,sw,win.rowUnique,win.colUnique,win.rowKeys,win.colKeys,
    (same _ (by decide) (by decide)).trans win.first,by rw [same _ (by decide) (by decide)];exact win.mapLive.trans qf,inverse⟩
  have saved':SavedGramCell (recordOf side a) floor (out.indices 31) n b win.rows.length win.cols.length (out.indices 190480)
      (out.indices 190482) (out.indices 191000) cp bp M out.memory:=by
    rw [same 190480 (by decide) (by decide),same 190482 (by decide) (by decide),same 191000 (by decide) (by decide)]
    exact ord ▸ saved
  refine ⟨_,out,book,M,cp,bp,execute_sequence _ _ _ _ _ _ _ ex hg cache,halted_sequence _ _ _ hf,?_,saved',acc,?_,?_,(same _ (by decide) (by decide)).trans rowPtr,(same _ (by decide) (by decide)).trans colPtr,(same _ (by decide) (by decide)).trans invPtr,?_,?_⟩
  · change u+1+v≤ indexedWindowClock (n-d) win.rows.length win.cols.length+1+cacheCellClock (n-d) b win.rows.length win.cols.length;exact Nat.add_le_add (Nat.add_le_add_right cost 1) bill
  · change f.indices 31=_;rw [growth];change g.indices 31+_+_=a.indices 31+spatialCellSpace (n-d) win.rows.length win.cols.length
    rw [front];unfold spatialCellSpace;ring
  · intro z lo away;apply (frame z (lo.trans_le grow) (ord.symm ▸ away)).trans (old _ lo)
  · intro i hi
    have facts: ∀ i ∈ sweepInts, 186000 ≤ i ∧ i∉[187467,187469,187470,187471,190527,190528,190529] ∧ windowIndexKept i ∧ i∉windowBookFields ∧ inverseIndexKept i ∧ i∉[191004,191000,31,180012,181220,183048]:=by decide +kernel
    obtain ⟨a1,a2,a3,a4,a5,a6⟩:=facts i hi
    exact (idx _ a1 a2).trans (ck _ a3 a4 a5 a6)
  · intro i hi
    have facts: ∀ i ∈ sweepReals, 186000 ≤ i ∧ windowRealKept i ∧ inverseRealKept i:=by decide +kernel
    obtain ⟨lo,ok1,ok2⟩:=facts i hi;exact (reg i lo).trans (rr i ok1 ok2)
end NLARootBatch.MomentConstruction
end
