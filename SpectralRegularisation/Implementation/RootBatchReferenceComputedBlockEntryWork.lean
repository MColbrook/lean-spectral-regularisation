module

public import SpectralRegularisation.Implementation.RootBatchReferenceCanonicalBlockWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSplitTaylorOrdinalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem computed_block_entry {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) (alpha beta:Fin (r*s))
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ports:PairOperandPorts a (n-d) (r*s) h i.val g j.val (a.indices 192406) (a.indices 192405) B E (bk.record h h0 i ic).cols.length
      (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr (bk.record g g0 j jc).colPtr (bk.record g g0 j jc).cols.length)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let J:=bk.record g g0 j jc
    let F:=cellFeature x U g (sortedRankCell x g j) (splitTaylor alpha).1 (splitTaylor alpha).2.val
    let V:=cellFeature x U h (sortedRankCell x h i) (splitTaylor beta).1 (splitTaylor beta).2.val
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    PairMomentOperands (blockState a alpha.val beta.val) J.cols.length (blockFWords a alpha.val) (blockXWords a beta.val) (blockLabels a) (blockPositions a) ∧
    PairMomentSourceSafe (blockState a alpha.val beta.val) J.cols.length (blockLabels a) (blockPositions a) ∧
    (∀ z,z<J.cols.length → blockLabels a z<n-d ∧ blockPositions a z<n-d) ∧
    ‖(8:ℂ)*(∑ z∈Finset.range J.cols.length,star (blockFWords a alpha.val z)*blockXWords a beta.val z)-
      (∑ y,∑ t,star (F y)*G y t*V t)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro J F V G
  let state:=blockState a alpha.val beta.val
  have conf:=@named_block_ports a _ _ _ _ _ _ _ _ _ _ _ _ _ alpha.val beta.val ports
  rw [←split_taylor_index alpha,←split_taylor_index beta] at conf
  have arena:state.indices 192100=a.indices 192100:=by simp [state,blockState,momentColumnState,momentBetaState,Function.update_apply]
  have front:state.indices 31=a.indices 31:=by simp [state,blockState,momentColumnState,momentBetaState,Function.update_apply]
  obtain ⟨labels,pos,u,v,inputs,safe,small,accurate⟩:=certified_pair_operands (a:=state) bk hist last final same h0 g0 i j ic jc
    (splitTaylor alpha).1 (splitTaylor alpha).2 (splitTaylor beta).1 (splitTaylor beta).2 depth rep active src
    (by simpa only [split_taylor_index] using conf) cached n1 unit (arena.symm ▸ previous) (by rwa [arena,front]) frozen
  obtain ⟨words,canonical,guards⟩:=canonical_block_words inputs safe
  refine ⟨canonical,guards,?_,?_⟩
  · intro z fit
    rw [(words z fit).1,(words z fit).2.1]
    exact small z fit
  · have sumEq:(∑ z∈Finset.range J.cols.length,star (blockFWords a alpha.val z)*blockXWords a beta.val z)=
        ∑ z∈Finset.range J.cols.length,star (u z)*v z:=by
      apply Finset.sum_congr rfl
      intro z hz
      have eq:=words z (Finset.mem_range.mp hz)
      rw [eq.2.2.1,eq.2.2.2]
    rw [sumEq];exact accurate
end NLARootBatch.MomentGeometry
end
