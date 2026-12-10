module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectedRowPriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOrdinalTargetLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTightPaperRowSpansWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFrozenDirectoryAtBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

/-- A genuine compact cofactor and its selected node in ordinary operand
ports produce the paper row and the smaller prefix needed by the outer scan. -/
theorem priced_row_from_source_prefix {p:Parameters} {A base:CMatrix p.n} {k r l floor B arena b m:ℕ} {orig ready selected:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (side:Bool) (a:MachineState) (dim:a.indices 177003=p.n) (j:Fin m) (z:ℂ)
    (rad:‖z‖≤2) (nz:∀ i:Fin p.n,z≠D.eigenvals i) (rj:Fin r) (lj:Fin l) (P:ℝ)
    (pos:0<P) (bounded:actualTargetNorm D z rj lj side/P≤2) (Q R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ)
    (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j) (upper:∀ i j:Fin p.n,j.val < i.val → R i j=0)
    (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ) (mat:finalBasisMatrix p.n basis=Q)
    (old:ℕ→ℝ) (pre:∀ t,t<B → a.memory t=old t)
    (lf:floor≤B) (src:B≤a.indices 177011) (safe:a.indices 177011+2≤a.indices 177027)
    (dir:a.indices (sourcePort side 177012)=arena) (room:panelOffset (a.indices (directionPanel side)) p.n m≤a.indices 177027)
    (node:complexWord a.memory (a.indices 177010+2*j.val)=z) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let perm:=sortedPermutation levels
    let lev:=orderedLevel levels
    let s:=originalScene a side j.val
    let w:=numeratorWidth side r l
    let x:=fun i=>observedSource side D.X₀ D.W₀ (perm i)
    let y:=fun i=>targetSourceCoordinate side D z rj lj P (perm i)
    QRPrefix le_rfl x (fun i=>2^lev i) Q R →
    a.indices (sourcePort side 177014)=groupCount lev → a.indices (sourcePort side 177016)=w →
    originalCompactAt a side j.val w+2*w≤a.indices 177011 →
    (∀ i<w,NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side j.val w) i=orientedAdjugateWord side D z rj lj i/(P:ℂ)) →
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (arena+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor B old ∧
      cachedR lev triangle g floor B arena old) →
    arena+21*groupCount lev+21≤B → FinalQRecord p.n b (arena+21*groupCount lev) floor old q basis → (∀ i,7 ≤ i → q i=0) →
    ∃ (row:PaperRow p.n),row.Inputs s side ∧ row.ReadSpans s side (a.indices 177011+2) ∧
      (if side then Nonempty (LeftSourceRow row D z lj P) else Nonempty (RightSourceRow row D z rj P)) ∧
      row.cost w≤selectedRowPrice p.n p.L b w (a.indices 177027) :=by
  intro levels perm lev s w x y qr count width range vals caches ends tail zero
  let c:=allocatedTarget s
  obtain ⟨sd,st,sc,sa,cw,cn,zn,compact,words,mem,output⟩:=original_target_scene_layout a side j dim width range safe room z node
  have sf:B≤s.indices 31:=by rw [st];omega
  have retained(t:ℕ)(ht:t<B):s.memory t=old t:=(mem t (ht.trans_le src)).trans (pre t ht)
  have adr:c.indices 133001=arena:=sa.trans dir
  have normal(i:ℕ)(hi:i<w):compactValue c side i=orientedAdjugateWord side D z rj lj i/(P:ℂ):=(words i hi).trans (vals i hi)
  have nSpan:c.indices 132750+2≤a.indices 177011+2:=cn ▸ le_rfl
  have low:c.indices 132750+2≤s.indices 31:=nSpan.trans (st ▸ safe)
  have cSpan:compactRowBase c side+2*c.indices 143000≤a.indices 177011+2:=by rw [compact,cw];omega
  have cBig:compactRowBase c side+2*c.indices 143000≤s.indices 31:=cSpan.trans (st ▸ safe)
  obtain ⟨all,tailC,rangeC⟩:=frozen_source_directory_at_target side D levels triangle old q basis s sf lf retained adr ends caches tail
  have endFloor:floor≤s.indices 31:=lf.trans sf
  obtain ⟨gs,fs,data,_,oriented,shapes⟩:=normalized_reference_row obs flag D values X W side s sd z rad nz rj lj P pos bounded Q R triangle readR upper q basis mat
    qr (sc.trans count) cw zn low cBig normal all rangeC endFloor tailC output
  let row:=physicalPaperRow lev b gs fs q basis y x R
  have shrink:B≤a.indices 177011+2:=by omega
  obtain ⟨small,tailS,_⟩:=frozen_source_directory_at_bound side D levels triangle old q basis s shrink sf lf retained adr ends caches tail
  have slot:c.indices 133001+21*groupCount lev+21≤a.indices 177011+2:=by rw [adr];omega
  have spans:=tighten_paper_row levels D side row s triangle data (st ▸ safe) (lf.trans shrink) rfl rfl shapes small slot tailS cw nSpan cSpan
  have cost:=observed_paper_row_price obs flag s side D triangle row data rfl rfl shapes all tailC endFloor zero
  rw [st] at cost
  exact ⟨row,data,spans,oriented,cost⟩
end NLARootBatch.ReferenceTransport
end
