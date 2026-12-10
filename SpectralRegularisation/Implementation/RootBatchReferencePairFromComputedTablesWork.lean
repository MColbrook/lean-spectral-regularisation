module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredPairInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFillFeatureSlabWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem pair_from_computed_tables {n d p floor top start T r s B E h g β:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) (col:Fin r)(ex:Fin s)(beta:β<r*s)
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ports:PairOperandPorts a (n-d) (r*s) h i.val g j.val (col.val*s+ex.val) β B E (bk.record h h0 i ic).cols.length
      (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr (bk.record g g0 j jc).colPtr (bk.record g g0 j jc).cols.length)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let I:=bk.record h h0 i ic
    let J:=bk.record g g0 j jc
    let coarse:=fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)
    ∃ (pos:Fin J.cols.length→Fin I.rows.length) (labels positions:ℕ→ℕ) (u v:ℕ→ℂ),
      Function.Injective pos ∧ (∀ z,I.rows[(pos z).val]=J.cols[z.val]) ∧
      (∀ z:Fin J.cols.length,labels z.val=(J.cols[z.val]).val ∧ positions z.val=(pos z).val ∧
        u z.val=cellFeature x U g (sortedRankCell x g j) col ex.val J.cols[z.val] ∧
        ‖v z.val-(4:ℂ)*∑ t∈Finset.range I.cols.length,(⟨I.M false (pos z).val t,I.M true (pos z).val t⟩:ℂ)*coarse β t‖≤16*rowTolerance n (momentPackingBits n p)) ∧
      PairMomentOperands a J.cols.length u v labels positions ∧ PairMomentSourceSafe a J.cols.length labels positions:=by
  classical
  intro I J coarse
  have eOld:E≤old.indices 31:=by rw [final];exact Nat.le_add_right _ _
  have keep(z:ℕ)(low:z<top):old.memory z=seed.memory z:=
    (same z ((low.trans_le bk.upper).trans_le bk.room)).trans (hist.frozen z (low.trans_le bk.upper))
  let W:=cachedWindowCopy I (bk.fits h h0 i) keep
  let V:=cachedWindowCopy J (bk.fits g g0 j) keep
  have got:ComputedColumns p floor _ E (r*s) h (r*s) i W coarse old:=⟨cached.values,cached.live⟩
  have cap:J.cols.length≤n-d:=(cached_cell_count J).trans_le (cached_cell_count_le x g _)
  have extent:featureSlabSlot B (n-d) (r*s) g j.val+2*(J.cols.length*(r*s))≤E:=by
    rw [last];exact feature_slab_room (by omega) j.isLt cap B
  have ca:=Nat.mul_le_mul_right s col.isLt
  change (col.val+1)*s≤r*s at ca;rw [Nat.add_mul,Nat.one_mul] at ca
  have alpha:col.val*s+ex.val<r*s:=by have:=ex.isLt;omega
  let F:=fun z=>if zf:z<J.cols.length then cellFeature x U g (sortedRankCell x g j) col ex.val J.cols[z] else 0
  have words(z:ℕ)(zf:z<J.cols.length):NLAPolynomialDegree.readComplex old.memory (featureSlabSlot B (n-d) (r*s) g j.val)
      (z*(r*s)+(col.val*s+ex.val))=F z:=by
    have cap:=Nat.mul_le_mul_right (r*s) zf
    change (z+1)*(r*s)≤J.cols.length*(r*s) at cap;rw [Nat.add_mul,Nat.one_mul] at cap
    have sameWords:NLAPolynomialDegree.readComplex old.memory (featureSlabSlot B (n-d) (r*s) g j.val)
        (z*(r*s)+(col.val*s+ex.val))=
        NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) g j.val) (z*(r*s)+(col.val*s+ex.val)):=by
      apply read_complex_words <;>apply same <;>omega
    rw [sameWords,show z*(r*s)+(col.val*s+ex.val)=(z*r+col.val)*s+ex.val by ring]
    simpa only [F,dif_pos zf,J] using hist.computed g g0 j jc (Or.inl g0) z zf col ex
  obtain ⟨pos,labels,positions,u,v,inj,map,estimate,inputs,safe⟩:=stored_pair_inputs old a W V depth rep active src ports alpha beta
    F coarse words (extent.trans eOld) got ((bk.upper.trans bk.room).trans eOld) previous current frozen
  refine ⟨pos,labels,positions,u,v,inj,map,?_,inputs,safe⟩
  intro z;obtain ⟨l,row,read,err⟩:=estimate z
  exact ⟨l,row,by simpa only [F,dif_pos z.isLt] using read,err⟩
end NLARootBatch.MomentGeometry
end
