module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedSourcePanelWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSelectedScanPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyReachedGroupSourceDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

open NLARootBatch.ReferenceStarter

/-- The two entire selected panels consume the same original four-sweep
memory and the two actual compact cofactor tables. -/
theorem priced_selected_panels_from_reached_groups {p:Parameters} {A base:CMatrix p.n} {k r l G m:ℕ} {orig ready selected out:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (source:ReachedGroupSources (p:=p) D G ready out)
    (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (a:MachineState) (dim:a.indices 177003=p.n) (num:a.indices 177004=m)
    (z:Fin m→ℂ) (rj:Fin m→Fin r) (lj:Fin m→Fin l) (P:Bool→Fin m→ℝ)
    (rad:∀ i,‖z i‖≤2) (nz:∀ i t,z i≠D.eigenvals t) (pos:∀ side i,0<P side i)
    (norm:∀ side i,actualTargetNorm D (z i) (rj i) (lj i) side/(P side i)≤2)
    (old:∀ t,t<out.indices 31→a.memory t=out.memory t) (src:out.indices 31≤a.indices 177011)
    (safe:∀ side,a.indices 177011+2≤a.indices (directionPanel side))
    (room:∀ side,panelOffset (a.indices (directionPanel side)) p.n m≤a.indices 177027)
    (queries:a.indices 177010+2*m≤a.indices 177011)
    (node:∀ i:Fin m,complexWord a.memory (a.indices 177010+2*i.val)=z i)
    (dir:∀ side,a.indices (sourcePort side 177012)=out.indices (descriptorArenaPort side))
    (count:∀ side,a.indices (sourcePort side 177014)=out.indices 180012)
    (width:∀ side,a.indices (sourcePort side 177016)=numeratorWidth side r l)
    (cap:∀ side,a.indices (sourcePort side 177018)+2*(m*numeratorWidth side r l)≤a.indices 177011)
    (words:∀ (side:Bool) (i:Fin m) (j:ℕ),j<numeratorWidth side r l→
      NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side i.val (numeratorWidth side r l)) j=
      orientedAdjugateWord side D (z i) (rj i) (lj i) j/(P side i:ℂ)) :
    ∃ rows:Bool→ℕ→PaperRow p.n, (∀ side,FrozenSelectedPanel a side (rows side) m) ∧
      (∀ i:Fin m,Nonempty (RightSourceRow (rows false i.val) D (z i) (rj i) (P false i)) ∧
        Nonempty (LeftSourceRow (rows true i.val) D (z i) (lj i) (P true i))) ∧
      ∀ side,rowCostPrefix (rows side) (numeratorWidth side r l) m≤m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth side r l) (a.indices 177027)+2) :=by
  classical
  rcases source with ⟨Q,R,U,V,q,raw,qr,qu,cache,tails,mat,zeros,nGroups,_,_,_,_,_,lf⟩
  let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let lev:=orderedLevel lv
  have sideRows(side:Bool):∃ rows:ℕ→PaperRow p.n,FrozenSelectedPanel a side rows m ∧
      ∀ i:Fin m,(if side then Nonempty (LeftSourceRow (rows i.val) D (z i) (lj i) (P side i)) else Nonempty (RightSourceRow (rows i.val) D (z i) (rj i) (P side i))) ∧ (rows i.val).cost (numeratorWidth side r l)≤selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth side r l) (a.indices 177027):=by
    let S:=if side then U else Q
    let T:=if side then V else R
    have cert:QRPrefix le_rfl (fun i=>observedSource side D.X₀ D.W₀ (sortedPermutation lv i)) (fun i=>2^lev i) S T:=by
      cases side <;> first | exact qr | exact qu
    have tailptr:tailAddress side out=out.indices (descriptorArenaPort side)+21*groupCount lev:=by
      unfold tailAddress;rw [nGroups]
    apply priced_panel_from_source_prefix obs flag D values X W side a dim num z rj lj (P side) rad nz (pos side) (norm side)
      S T (extendR T) (fun i j=>by simp [extendR,i.isLt,j.isLt]) (fun i j hij=>cert.upper hij)
      (q side) (fun b i j=>complexPlane b (raw side i j)) (mat side) out.memory old lf src (safe side) (dir side)
      (room side) queries node cert ((count side).trans nGroups) (width side) (cap side) (words side)
    · intro g; exact ⟨(cache side g).2,(cache side g).1⟩
    · rw [←tailptr];exact (ends side).trans lf
    · rw [←tailptr];exact tails side
    · exact zeros side
  exact ⟨fun side=>(sideRows side).choose,fun side=>(sideRows side).choose_spec.1,
    (fun i=>⟨((sideRows false).choose_spec.2 i).1,((sideRows true).choose_spec.2 i).1⟩),
    fun side=>selected_scan_price_from_rows (sideRows side).choose (fun i=>((sideRows side).choose_spec.2 i).2)⟩
end NLARootBatch.ReferenceTransport
end
