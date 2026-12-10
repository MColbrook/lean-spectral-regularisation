module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedFrozenTargetWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalPaperRowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient

/-- All occupied row products, final Q record, and mixed-QR error estimates
in the consumer's original selected-target entry. The row and numerical
witnesses remain available for later prefix transport and cost checks. -/
theorem observed_physical_paper_row {p:Parameters} {A base:CMatrix p.n} {k r l floor limit b:ℕ} {orig ready selected:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (side:Bool) (a:MachineState) (dim:a.indices 0=p.n) (z:ℂ) (rad:‖z‖≤2) (nz:∀ i:Fin p.n,z≠sourcePole side D i)
    (y:Fin p.n→ℂ) (x:Fin p.n→EuclideanSpace ℂ (Fin p.n)) (Q R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ)
    (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j) (upper:∀ i j:Fin p.n,j.val < i.val → R i j=0)
    (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ) (matrix:finalBasisMatrix p.n basis=Q)
    (normed:‖∑ i,y i • x i‖≤2) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let c:=allocatedTarget a
    QRPrefix le_rfl x (fun i=>2^lev i) Q R →
    a.indices 133002=groupCount lev → c.indices 143000=numeratorWidth side r l →
    complexWord c.memory (c.indices 132750)=z → c.indices 132750+2≤a.indices 31 →
    compactRowBase c side+2*c.indices 143000≤a.indices 31 →
    (∀ i:Fin p.n,(∑ t∈Finset.range (numeratorWidth side r l),scaledNumeratorEntry side D (sortedPermutation levels i) t*compactValue c side t)/
      (z-sourcePole side D (sortedPermutation levels i))=y i) →
    (∀ i:Fin p.n,‖y i‖≤2*groupScale (2^lev i)) →
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (c.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 31) c.memory ∧
      cachedR lev triangle g floor (a.indices 31) (c.indices 133001) c.memory) →
    c.indices 133001+21*groupCount lev+21≤a.indices 31 → limit≤a.indices 31 →
    FinalQRecord p.n b (c.indices 133001+21*groupCount lev) limit c.memory q basis →
    directionSlot c side+2*p.n≤a.indices 31 →
    ∃ (gs:ℕ→SelectedGroup) (fields:ℕ→ℕ→ℕ),
      let row:=physicalPaperRow lev b gs fields q basis y x R
      row.Inputs a side ∧ row.ReadSpans a side (a.indices 31) ∧
      ∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g :=by
  intro levels lev c qr count width node nc compact act bound records last low tail out
  have anchor : c.indices 132797=a.indices 31:=(allocated_target_layout a).2.2.2.1
  have top : c.indices 133011=a.indices 31+2*p.n:=(allocated_target_layout a).2.2.2.2.1.trans (by rw [dim])
  have sum:c.indices 132797+2*p.n≤c.indices 133011:=by rw [anchor,top]
  have directory:c.indices 133001+21*groupCount lev≤c.indices 132797:=by omega
  obtain ⟨gs,fs,book,part,shape⟩:=observed_frozen_target obs flag D values side R triangle readR c z y width node
    (anchor ▸ nc) (anchor ▸ compact) upper sum rad nz act bound directory (anchor ▸ records)
  have budget(i:Fin p.n):(2*p.n)^4≤2^(2^lev i):=(observed_table_dimension_budget p ready i).2
  obtain ⟨data,spans⟩:=paper_row_of_physical_factors lev a side gs fs q basis y x Q R qr matrix bound normed
    budget count (fun g=>(shape g).1) book part last low anchor tail out
  exact ⟨gs,fs,data,spans,shape⟩
end NLARootBatch.ReferenceTransport
end
