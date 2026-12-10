module

public import SpectralRegularisation.Implementation.RootBatchReferenceComputedBlockEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem accurate_moment_block_from_computed_tables {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) 
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ports:PairOperandPorts a (n-d) (r*s) h i.val g j.val (a.indices 192406) (a.indices 192405) B E (bk.record h h0 i ic).cols.length
      (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr (bk.record g g0 j jc).colPtr (bk.record g g0 j jc).cols.length)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (pc:a.pc=0)(positive:0<a.indices 192101)
    (rows:momentRowOffset a+r*s≤a.indices 192101)(cols:momentColOffset a+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let J:=bk.record g g0 j jc
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃ t f,execute writeMomentBlock t a=some f ∧ Halted writeMomentBlock f ∧
      t≤r*s*(momentBlockFee J.cols.length (r*s) (blockLabels a) (blockPositions a)+2)+3 ∧
      MomentBlockPrefix a J.cols.length (r*s) (blockFWords a) (blockXWords a) (r*s) f ∧
      ∀ alpha beta:Fin (r*s),
        let F:=cellFeature x U g (sortedRankCell x g j) (splitTaylor alpha).1 (splitTaylor alpha).2.val
        let V:=cellFeature x U h (sortedRankCell x h i) (splitTaylor beta).1 (splitTaylor beta).2.val
        ‖NLAPolynomialDegree.readComplex f.memory (momentBlockAddress a alpha.val beta.val) 0-
         (∑ y,∑ t,star (F y)*G y t*V t)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro J G
  have data(alpha beta:Fin (r*s)):=computed_block_entry bk hist last final same h0 g0 i j ic jc alpha beta depth rep active src ports cached n1 unit previous current frozen
  obtain ⟨t,f,run,halt,bill,finished⟩:=write_full_moment_block a pc J.cols.length (r*s)
    (blockFWords a) (blockXWords a) (blockLabels a) (blockPositions a) ports.features positive rows cols room
    (fun b hb c hc=>(data ⟨c,hc⟩ ⟨b,hb⟩).1)
    (fun b hb c hc=>(data ⟨c,hc⟩ ⟨b,hb⟩).2.1)
  refine ⟨t,f,run,halt,bill,finished,?_⟩
  intro alpha beta F V
  rw [finished.done beta.val beta.isLt alpha.val alpha.isLt]
  exact (data alpha beta).2.2.2
end NLARootBatch.MomentGeometry
end
