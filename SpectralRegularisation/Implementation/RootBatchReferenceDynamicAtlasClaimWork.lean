module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowWithGeometryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowSuffixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
  NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootGeneralCandidate
  NLARootBatch.OccupiedGroups NLARootBatch.Gather NLAFFTClientCauchyDenseCanonicalData Matrix
open scoped Matrix.Norms.L2Operator BigOperators
def computeLowAndPublish(side:Bool):=sequenceProgram measuredLowWithGeometry (publishCurrentAtlas side)
def processed_current_source_claim {p:Parameters}{A base:CMatrix p.n}{j r l F G τ floor start live:ℕ}{b ready sel:MachineState}
    (obs:RoundObservation p A base j b ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)
    (mw:D.W₀=physicalW p.n b)(mv:D.eigenvals=physicalValues p.n b)(z:Fin p.n→ℂ)(pick:Selected D z)(side:Bool)(R:ℕ→ℕ→ℂ)
    (s:MachineState) : Prop :=
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let T:=τ+14
    let d:=highCount (orderedLevel lv) τ
    let k:=p.n-d
    let prec:=momentPrecision τ p.n
    let x:=sortedLowPole D lv side d
    let nb:=taylorDepth τ p.n
    SourceView p.n lv D.X₀ D.W₀ D.eigenvals F s → SpatialBankWords p.n d τ prec s →
    IntegerGramBank p.n d prec R (s.indices (mantissaPort side)) s →
    StoredAtlasWindows prec T floor (s.indices (gramDirectoryPort side)) (s.indices 31) x R s.memory →
    QuerySource x T start live s →
    ∃ (t v:ℕ)(data f:MachineState)(ranks:Bool→ℕ)(origins:Bool→MachineState),
      let rank:=ranks side
      let W:=(T+1)*k*(rank*nb)
      let size:=W+k+1
      let U:=rawMatrix data.memory (data.indices (lowSlotBase side+1)) k rank
      let Gram:=(tailMatrix d p.n R)ᴴ*tailMatrix d p.n R
      execute (computeLowAndPublish side) (t+1+v) s=some f ∧ Halted (computeLowAndPublish side) f ∧
      t≤observedLowPrice p.n p.L r+observedLowPrice p.n p.L l+1+7*lowGeometryPorts.length ∧
      v≤sourceAtlasPrice T p.n k rank nb (data.indices 31) prec ∧
      (∀orientation,LowStoredAt D lv orientation d z pick (ranks orientation) (origins orientation) data) ∧
      f.indices (atlasDimensionPort side)=size ∧ f.indices (atlasSingletonPort side)=W ∧
      f.indices (atlasBasePort side)+2*size^2≤f.indices 31 ∧ data.indices 31≤f.indices (atlasBasePort side) ∧
      (∀i,i<s.indices 31 → f.memory i=s.memory i) ∧ QuerySource x T start live f ∧
      (∀orientation,LowStoredAt D lv orientation d z pick (ranks orientation) (origins orientation) f) ∧
      ∀pt:ℂ,‖pt‖≤2 → ∀i j:ActiveAtlasTerm k rank nb T,i.active x pt → j.active x pt →
        ‖i.entry f.memory (f.indices (atlasBasePort side)) size W j-gramVectorPair Gram (i.vector x U) (j.vector x U)‖≤128*(k:ℝ)^2*((2:ℝ)^prec)⁻¹
end NLARootBatch.MomentGeometry
end
