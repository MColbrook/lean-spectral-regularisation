module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRecurrentSpatialBookWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIntegerBankFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyRRowsFromDenseBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineOriginalInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
 NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootGeneralCandidate
 NLARootBatch.Gather NLAResolventTrueVectors NLARootBatch.ExactHead NLARootBatch.MomentEmbed
 NLARootBatch.TriangularPreparation NLALocalIterationMixedMomentContraction
open scoped Matrix.Norms.L2Operator
structure ResidentSideInput {n r l:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(lv:Fin n→ℕ)
    (side:Bool)(d k τ floor:ℕ)(hd:d≤n)(R:Bool→CMatrix n)(origin a:MachineState):Prop where
  low:LowStoredAt D lv side d z pick k origin a
  spatial:ResidentSpatialSide (n:=n) (d:=d) side (fun i:Fin (n-d)=>sortedPoles D lv side (lowSortedIndex d i))
    (momentPrecision τ n) (τ+14) floor (a.indices (gramDirectoryPort side)) (extendR (R side)) a
  grid:IntegerGramBank n d (momentPrecision τ n) (extendR (R side)) (a.indices (mantissaPort side)) a
  span:a.indices (headPort side)+n≤a.indices 31
  heads:∀i:Fin n,a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R hd side i
theorem ResidentSideInput.move {n r l:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}{lv:Fin n→ℕ}
    {side:Bool}{d k τ floor:ℕ}{hd:d≤n}{R:Bool→CMatrix n}{ori a f:MachineState}
    (c:ResidentSideInput D z pick lv side d k τ floor hd R ori a)(frame:MeasurementFrame a f)
    (gp:f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side)):
    ResidentSideInput D z pick lv side d k τ floor hd R ori f:=by
  have mp:f.indices (mantissaPort side)=a.indices (mantissaPort side):=frame.source _ (by cases side <;>decide)
  have hp:f.indices (headPort side)=a.indices (headPort side):=frame.source _ (by cases side <;>decide)
  have lp:f.indices (leasedSlot side)=a.indices (leasedSlot side):=frame.source _ (by cases side <;>decide)
  have restoreKeys:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v):=by
    have facts:∀pair∈sourceControlPairs,permanentGeometryPort side pair.2∈savedHierarchyKeys:=by cases side <;>decide +kernel
    exact fun u v h=>frame.saved _ (facts (u,v) h)
  obtain ⟨start,live,saved⟩:=c.spatial.query
  have data:=resident_after_unchanged_regions c.spatial.windows saved frame.growth
    (fun i _ h=>frame.memory i (Nat.lt_of_lt_of_le h c.spatial.windows.room)) (fun i _ h=>frame.memory i h) restoreKeys
  refine ⟨c.low.transport frame.growth frame.memory (by intro j b;apply frame.source;interval_cases j <;>cases side <;>decide),
    ?_,?_,?_,?_⟩
  · rw [gp];exact ⟨data.1,⟨start,live,data.2⟩⟩
  · rw [mp];exact c.grid.copy frame.growth frame.memory
  · rw [hp];exact c.span.trans frame.growth
  · intro i
    have pp:leasedSlot side=headPort side:=by cases side <;>rfl
    have small:a.indices (leasedSlot side)+i.val < a.indices 31:=by rw [pp];have:=c.span;have:=i.isLt;omega
    rw [lp,frame.memory _ small];exact c.heads i
end NLARootBatch.LocalTarget
end
