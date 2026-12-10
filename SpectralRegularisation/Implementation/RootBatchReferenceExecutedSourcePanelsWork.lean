module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedReachedPanelsWork
public import SpectralRegularisation.Implementation.RootBatchBothFrozenPanelsWork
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

open NLARootBatch.ReferenceStarter NLARootBatch.Gather NLAResolventVectorAccuracy

/-- The two entire selected panels consume the same original four-sweep
memory and the two actual compact cofactor tables. -/
theorem execute_both_reached_source_panels {p:Parameters} {A base:CMatrix p.n} {k r l G m:ℕ} {orig ready selected out:MachineState}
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
      orientedAdjugateWord side D (z i) (rj i) (lj i) j/(P side i:ℂ))
    (pc:a.pc=0) (zero:a.indices 143010=0) (one:a.indices 176997=1)
    (active:a.indices (selectedPanel true)=a.indices (sourcePort true 177018))
    (separate:panelOffset (a.indices (directionPanel true)) p.n m≤a.indices (directionPanel false)) :
    ∃ t f, execute bothSelectedScans t a=some f ∧ Halted bothSelectedScans f ∧
      t≤m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth true r l) (a.indices 177027)+2)+
        m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth false r l) (a.indices 177027)+2)+7 ∧
      (∀ i:Fin m,‖panelVector p.n f false i-(((P false i)⁻¹:ℝ):ℂ) • plainColumn (sourceRight D (z i) (rj i))‖≤1/(10000*(p.n:ℝ)^4)) ∧
      (∀ i:Fin m,‖panelVector p.n f true i-(((P true i)⁻¹:ℝ):ℂ) • rowVec (sourceLeft D (z i) (lj i))‖≤1/(10000*(p.n:ℝ)^4)) ∧
      (∀ k,selectedPersistent k=true → k≠143010 → f.indices k=a.indices k) ∧ ∀ x,x<a.indices 177011 → f.memory x=a.memory x:=by
  obtain ⟨rows,panels,original,clock⟩:=priced_selected_panels_from_reached_groups obs flag D values X W source ends a dim num
    z rj lj P rad nz pos norm old src safe room queries node dir count width cap words
  obtain ⟨t,f,run,halt,ticks,accurateL,accurateR,ports,memory⟩:=both_frozen_panels a pc (rows true) (rows false) p.order
    (panels true) (panels false) zero one active separate
  rw [width true,width false] at ticks
  refine ⟨t,f,run,halt,by have:=clock false;have:=clock true;omega,?_,?_,ports,memory⟩
  · intro i
    obtain ⟨h⟩:=(original i).1
    rw [←(rows false i.val).right_source D (z i) (rj i) h.perm (P false i) h.columns h.coordinates]
    exact accurateR i
  · intro i
    obtain ⟨h⟩:=(original i).2
    rw [←(rows true i.val).left_source D (z i) (lj i) h.d h.positive h.perm (P true i) h.columns h.coordinates]
    exact accurateL i
end NLARootBatch.ReferenceTransport
end
