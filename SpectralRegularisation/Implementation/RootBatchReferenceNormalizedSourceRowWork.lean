module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedPaperRowWork
public import SpectralRegularisation.Implementation.RootBatchOriginalTargetGroupIntegrandWork
public import SpectralRegularisation.Implementation.RootBatchOriginalCoordinateOrientationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

theorem normalized_reference_row {p:Parameters} {A base:CMatrix p.n} {k r l floor limit b:ℕ} {orig ready selected:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig) (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (side:Bool) (a:MachineState) (dim:a.indices 0=p.n) (z:ℂ) (rad:‖z‖≤2) (nz:∀ i:Fin p.n,z≠D.eigenvals i)
    (j:Fin r) (lidx:Fin l) (P:ℝ) (pos:0<P) (scaled:actualTargetNorm D z j lidx side/P≤2)
    (Q R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ) (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j)
    (upper:∀ i j:Fin p.n,j.val < i.val → R i j=0) (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ) (mat:finalBasisMatrix p.n basis=Q) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let perm:=sortedPermutation levels
    let lev:=orderedLevel levels
    let c:=allocatedTarget a
    let x:=fun i=>observedSource side D.X₀ D.W₀ (perm i)
    let y:=fun i=>targetSourceCoordinate side D z j lidx P (perm i)
    QRPrefix le_rfl x (fun i=>2^lev i) Q R →
    a.indices 133002=groupCount lev → c.indices 143000=numeratorWidth side r l →
    complexWord c.memory (c.indices 132750)=orientedPole side z → c.indices 132750+2≤a.indices 31 →
    compactRowBase c side+2*c.indices 143000≤a.indices 31 →
    (∀ h<numeratorWidth side r l,compactValue c side h=orientedAdjugateWord side D z j lidx h/(P:ℂ)) →
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (c.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 31) c.memory ∧
      cachedR lev triangle g floor (a.indices 31) (c.indices 133001) c.memory) →
    c.indices 133001+21*groupCount lev+21≤a.indices 31 → limit≤a.indices 31 →
    FinalQRecord p.n b (c.indices 133001+21*groupCount lev) limit c.memory q basis →
    directionSlot c side+2*p.n≤a.indices 31 →
    ∃ (gs:ℕ→SelectedGroup) (fields:ℕ→ℕ→ℕ),
      let row:=physicalPaperRow lev b gs fields q basis y x R
      row.Inputs a side ∧ row.ReadSpans a side (a.indices 31) ∧
      (if side then Nonempty (LeftSourceRow row D z lidx P) else Nonempty (RightSourceRow row D z j P)) ∧
      ∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g :=by
  intro levels perm lev c x y qr count width node nc compact comp records last low tail out
  obtain ⟨action,bound,ideal⟩:=actual_original_rows_for_groups obs flag D X W side z j lidx P pos scaled c comp
  have radius:‖orientedPole side z‖≤2:=by cases side <;> simpa [orientedPole] using rad
  have away(i:Fin p.n):orientedPole side z≠sourcePole side D i:=by
    cases side
    · exact nz i
    · intro h;apply nz i;exact star_injective h
  obtain ⟨gs,fs,data,spans,shape⟩:=observed_physical_paper_row obs flag D values side a dim (orientedPole side z) radius away y x Q R triangle readR upper q basis mat ideal
    qr count width node nc compact action bound records last low tail out
  refine ⟨gs,fs,data,spans,?_,shape⟩
  cases side
  · exact ⟨⟨perm,(fun _=>rfl),(fun _=>rfl)⟩⟩
  · refine ⟨⟨perm,actualLeftScale D,(fun i=>by unfold actualLeftScale;positivity),?_,fun _=>rfl⟩⟩
    intro i;exact actual_left_basis_column D (perm i)
end NLARootBatch.ReferenceTransport
end
