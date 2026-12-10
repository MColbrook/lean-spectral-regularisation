module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchAllSourceFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation

theorem LoadedReferenceFields.packed_sources {n r l start rows b d addr floor cap matrix poles q : ℕ}
    {left : Bool} {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {R : Bool→ℕ→ℕ→ℝ}
    {source image f : MachineState} {cols bias : Bool→ℕ}
    (data : LoadedReferenceFields rows b d q image f cols bias)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U source image)
    (resident : StoredRDescriptor floor cap addr n b d rows cols bias R image.memory)
    (mem : f.memory=image.memory) (capI : image.indices 31≤f.indices 31) (capR : cap≤f.indices 31) :
    PendingThin f n b rows q (fun p i j=>complexPlane p (U i j)) ∧ ResidentR f n b d rows R := by
  have natWord (o p : ℕ) (h : (o,p)∈groupNaturalFields) : f.indices p=referenceFields rows b d q image cols bias o:=data.natData (o,p) h
  have cc (p : Bool) : f.indices (columnPort p)=image.indices (planeColumn p):=by
    cases p
    · exact natWord 3 _ (by decide)
    · exact natWord 4 _ (by decide)
  have bb (p : Bool) : f.indices (biasPort p)=image.indices (planeBias p):=by
    cases p
    · exact natWord 5 _ (by decide)
    · exact natWord 6 _ (by decide)
  have rc (p : Bool) : f.indices (nextColumn p)=cols p:=by
    cases p
    · exact natWord 11 _ (by decide)
    · exact natWord 12 _ (by decide)
  have rb (p : Bool) : f.indices (nextBias p)=bias p:=by
    cases p
    · exact natWord 13 _ (by decide)
    · exact natWord 14 _ (by decide)
  have prec : GroupPrecision f n b rows q:=⟨natWord 0 _ (by decide),natWord 1 _ (by decide),natWord 2 _ (by decide),
    data.mesh,data.shift,data.radix,data.thinPlace,(by have:=resident.positive;omega),
    (cf.small.trans (min_le_left ..)).trans resident.small,resident.budget⟩
  refine ⟨cf.pending_thin prec cc bb capI (fun x _=>congrFun mem x),?_⟩
  refine ⟨natWord 1 132701 (by decide),natWord 10 132810 (by decide),natWord 2 132702 (by decide),data.mesh,data.shift,data.radix,data.rPlace,
    resident.positive,resident.small,resident.budget,resident.bounds,?_,?_,?_⟩
  · intro p;rw [rc];exact (resident.columnLive p).trans capR
  · intro p;rw [rb];exact (resident.biasLive p).trans capR
  · intro p;rw [rc,rb,mem];exact resident.data p
end NLARootBatch.ReferenceTransport
end
