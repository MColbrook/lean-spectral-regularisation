module

public import SpectralRegularisation.Implementation.RootBatchReferenceCollectPricedRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator


/-- Every selected ordinal of this orientation is reconstructed from the
same stored factors and normalized compact cofactor array. -/
theorem priced_panel_from_source_prefix {p:Parameters} {A base:CMatrix p.n} {k r l floor B arena b m:ℕ} {orig ready selected:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (side:Bool) (a:MachineState) (dim:a.indices 177003=p.n) (num:a.indices 177004=m)
    (z:Fin m→ℂ) (rj:Fin m→Fin r) (lj:Fin m→Fin l) (P:Fin m→ℝ)
    (rad:∀ i,‖z i‖≤2) (nz:∀ i t,z i≠D.eigenvals t) (pos:∀ i,0<P i)
    (norm:∀ i,actualTargetNorm D (z i) (rj i) (lj i) side/(P i)≤2)
    (Q R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ) (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j)
    (upper:∀ i j:Fin p.n,j.val < i.val → R i j=0) (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ)
    (mat:finalBasisMatrix p.n basis=Q) (old:ℕ→ℝ) (pre:∀ t,t < B → a.memory t=old t)
    (lf:floor≤B) (src:B≤a.indices 177011) (safe:a.indices 177011+2≤a.indices (directionPanel side))
    (dir:a.indices (sourcePort side 177012)=arena)
    (room:panelOffset (a.indices (directionPanel side)) p.n m≤a.indices 177027)
    (queries:a.indices 177010+2*m≤a.indices 177011)
    (node:∀ i:Fin m,complexWord a.memory (a.indices 177010+2*i.val)=z i) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let perm:=sortedPermutation levels
    let lev:=orderedLevel levels
    let w:=numeratorWidth side r l
    let x:=fun i=>observedSource side D.X₀ D.W₀ (perm i)
    QRPrefix le_rfl x (fun i=>2^lev i) Q R →
    a.indices (sourcePort side 177014)=groupCount lev → a.indices (sourcePort side 177016)=w →
    a.indices (sourcePort side 177018)+2*(m*w)≤a.indices 177011 →
    (∀ (i:Fin m) (h:ℕ),h < w → NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side i.val w) h=
      orientedAdjugateWord side D (z i) (rj i) (lj i) h/(P i:ℂ)) →
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (arena+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor B old ∧
      cachedR lev triangle g floor B arena old) →
    arena+21*groupCount lev+21≤B → FinalQRecord p.n b (arena+21*groupCount lev) floor old q basis → (∀ i,7 ≤ i → q i=0) →
    ∃ rows:ℕ→PaperRow p.n,FrozenSelectedPanel a side rows m ∧
      ∀ i:Fin m,(if side then Nonempty (LeftSourceRow (rows i.val) D (z i) (lj i) (P i)) else Nonempty (RightSourceRow (rows i.val) D (z i) (rj i) (P i))) ∧ (rows i.val).cost w≤selectedRowPrice p.n p.L b w (a.indices 177027) :=by
  intro levels perm lev w x qr count width cap words caches ends tail zero
  apply assemble_priced_target_rows a side D z rj lj P dim num safe room queries w (selectedRowPrice p.n p.L b w (a.indices 177027))
  intro i
  have endPanel:a.indices (directionPanel side)≤a.indices 177027:=by unfold panelOffset at room;omega
  have bounds:=Nat.mul_le_mul_right w i.isLt
  rw [Nat.succ_mul] at bounds
  have compact:originalCompactAt a side i.val w+2*w≤a.indices 177011:=by
    unfold originalCompactAt;omega
  obtain ⟨row,inputs,spans,source,cost⟩:=priced_row_from_source_prefix obs flag D values X W side a dim i (z i)
    (rad i) (nz i) (rj i) (lj i) (P i) (pos i) (norm i) Q R triangle readR upper q basis mat old pre lf src
    (safe.trans endPanel) dir room (node i) qr count width compact (words i) caches ends tail zero
  exact ⟨row,inputs,spans,source,cost⟩
end NLARootBatch.ReferenceTransport
end
