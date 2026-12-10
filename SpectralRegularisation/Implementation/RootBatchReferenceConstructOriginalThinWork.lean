module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFactorSourceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinSourceShapeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConstructThinGroupWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinOccupiedLocationsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinFactorPermanentPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinRetainedAfterStoreWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinDataAfterRecordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLAIndividualReferenceSelector



theorem construct_original_thin_group {p : Parameters} {r l F G : ℕ} (D : SourceData p.n r l)
    (ready : MachineState) (left : Bool) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    ∀ (g : Fin (groupCount lev)) (s : MachineState),s.pc=0 → s.indices 178100=p.n → s.indices 181220=g.val →
      StoredRun lev (s.indices 180013) g s.memory → s.indices 180013+5*g.val+5≤s.indices 31 →
      descriptorPointer left s+21≤s.indices 31 → SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s →
      NumeratorInputs D G s → G≤s.indices 31 →
      let start:=runStart lev g
      let size:=groupSize lev g
      let b:=2^(groupLevel lev g)
      let matrix:=s.indices 31
      let poles:=matrix+2*(size*numeratorWidth left r l)
      ∃ (t v w : ℕ) (source packed out : MachineState) (q : ℕ) (U : ℕ→ℕ→ℂ),
        execute (occupiedFactorProgram left) (t+1+v) s=some packed ∧ Halted (occupiedFactorProgram left) packed ∧
        execute (constructThinGroup left) (t+1+v+1+w) s=some out ∧ Halted (constructThinGroup left) out ∧
        FactoredNumerator left D levels start size matrix poles b q U source out ∧
        source.indices 0=size ∧ source.indices 1=numeratorWidth left r l ∧ OriginalFactorSource left D levels start size source ∧ NLARootBatch.Packed.ThinLocations matrix out ∧ (∀ k∈thinDataPorts,out.indices k=packed.indices k) ∧
        ThinRecord (descriptorPointer left s) b size packed out ∧
        (∀ x,x<matrix → (∀ i,isThinOffset i → x≠descriptorPointer left s+i) → out.memory x=s.memory x) ∧
        t≤15+directoryReadPrice lev g+∑ j∈Finset.range size,rowPriceAt D left levels (start+j) ∧
        v≤9*b+56+2200*(size+1)*(numeratorWidth left r l+1)^2+
          2*(size*q*(7*(26*b)+26)+4*size+q*(15*size+12)+34)+2 ∧
        w≤directoryReadPrice lev g+6*b+3*size+103 := by
  intro levels lev g s pc dim number row low arena view inputs fresh start size b matrix poles
  obtain ⟨t,v,panel,source,f,q,U,take,donePanel,prep,go,stop,certificate,locations,priorWords,prePrice,packPrice⟩:=
    occupied_factor_with_locations D ready left g s pc dim number row view inputs fresh
  have shape:=source_width_after_group_gather left levels g s panel source pc dim number row view inputs fresh take donePanel prep
  have origin:=original_factor_source_after_gather left levels g s panel source pc dim number row view inputs fresh take donePanel prep
  have keep:=occupied_factor_source_ports left go
  let d:MachineState:={f with pc:=0}
  have address : descriptorPointer left d=descriptorPointer left s:=by
    unfold descriptorPointer;rw [show d.indices (descriptorBasePort left)=s.indices (descriptorBasePort left)
      from keep _ (by cases left <;> decide),show d.indices 181220=s.indices 181220 from keep _ (by decide)]
  have present : StoredRun lev (d.indices 180013) g d.memory:=by
    rw [show d.indices 180013=s.indices 180013 from keep _ (by decide)]
    obtain ⟨h0,h1,h2,h3,h4⟩:=row
    exact ⟨(priorWords _ (by omega)).trans h0,(priorWords _ (by omega)).trans h1,(priorWords _ (by omega)).trans h2,
      (priorWords _ (by omega)).trans h3,(priorWords _ (by omega)).trans h4⟩
  obtain ⟨w,out,ex,done,record,wcost⟩:=write_record_from_directory lev g left d rfl
    ((keep _ (by decide)).trans number) present certificate.size
  rw [address] at record
  have hd (x : ℕ) (hx : matrix≤x) : out.memory x=f.memory x := by
    apply record.frame;intro i hi;change i=0 ∨ (3 ≤ i ∧ i ≤ 9) ∨ i=18 ∨ i=19 at hi
    change descriptorPointer left s+21≤matrix at arena;omega
  have retained:=certificate.after_lower_writes out.memory locations le_rfl (show matrix≤poles from Nat.le_add_right ..) hd
  let h:=relocateState (occupiedFactorProgram left).length out
  have full : FactoredNumerator left D levels start size matrix poles b q U source h := by
    apply retained.with_preserved_ports (f:=h) rfl
    exact written_factor_ports (s:=d) (f:=out) left ex
  have placed:=written_locations (s:=d) (out:=out) left (NLARootBatch.Packed.ThinLocations.mk locations.u locations.h locations.col locations.bias) ex
  have finalRecord : ThinRecord (descriptorPointer left s) b size f h :=
    ⟨record.rank,record.col,record.bias,record.poles,record.raw,record.thin,record.place,record.scale,record.frame,record.front⟩
  exact ⟨t,v,w,source,f,h,q,U,go,stop,execute_sequence _ _ _ _ _ _ _ go stop ex,halted_sequence _ _ _ done,full,shape.1,shape.2,origin,⟨placed.u,placed.h,placed.col,placed.bias⟩,written_factor_ports (s:=d) (f:=out) left ex,finalRecord,
    fun x hx safe=>(record.frame x safe).trans (priorWords x hx),prePrice,packPrice,wcost⟩
end NLARootBatch.ReferenceTransport
end
