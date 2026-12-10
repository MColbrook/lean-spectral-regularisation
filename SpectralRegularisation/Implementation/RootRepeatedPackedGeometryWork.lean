module

public import SpectralRegularisation.Implementation.RootRepeatedPriorWordsWork
public import SpectralRegularisation.Implementation.RootIndividualPackedGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLARootRecurrentPhase NLAMatrixMemoryRefinement
  NLADegreeOneStationaryCount NLARootIndividualCoordinateCall NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator

theorem repeated_packed_geometry {p : Parameters} {ref : SimpleMatrixPencil p.n} {row : Fin p.n→ℂ}
    {phase tr final : MachineState} {Z : ℂ} (prior : PriorWords ref row (packed final))
    (cl : Columns p.n {tr with pc:=0} final) (lev : phase.indices 91010=p.L)
    (ix : tr.indices 91010=phase.indices 91010) (scalar : rawScalar final=Z)
    (cap : ‖ref.B+Z • rowOuter ref.u row‖≤2) (old : ∀ i,‖ref.eigenvals i‖≤2) :
    let a:=packed final
    a.indices 0=p.n ∧ a.indices 91010=p.L ∧ NLALocalIterationImplicitReference.Geometry a ∧
      HEq (NLALocalIterationImplicitReference.currentMatrix a) (ref.B+Z • rowOuter ref.u row) :=by
  intro a
  obtain ⟨_,raw,_⟩:=preserved final p.n {tr with pc:=0} cl
  obtain ⟨n0,k,_,l,core,y,x,bx,bw,_,en,level⟩:=packed_words final
  have dim : a.indices 0=p.n:=n0.trans cl.dim
  have pl : a.indices 91010=p.L:=level.trans ((cl.high _ (by decide) (Or.inl (by decide))).trans (ix.trans lev))
  have hi (i : ℕ) (lo : 90000 ≤ i) (up : i < 128330) : a.indices i=final.indices i:=packed_high _ _ lo up
  have layout : a.indices 15=a.indices 120004 ∧ a.indices 16=final.indices 128313 ∧
      a.indices 17=a.indices 110013 ∧ a.indices 18=a.indices 110012 ∧ a.indices 19=a.indices 120002 ∧
      a.indices 20=a.indices 120003:=by
    exact ⟨l.trans (hi _ (by decide) (by decide)).symm,core,y.trans (hi _ (by decide) (by decide)).symm,
      x.trans (hi _ (by decide) (by decide)).symm,bx.trans (hi _ (by decide) (by decide)).symm,bw.trans (hi _ (by decide) (by decide)).symm⟩
  have endp : a.indices 31=tr.indices 31+2*p.n+2*p.n+4:=en.trans cl.ending
  have rptr : final.indices 128313=tr.indices 31+2*p.n+2*p.n:=cl.raw
  have space : final.indices 128313+2≤a.indices 31:=by rw [rptr,endp];omega
  obtain ⟨geo,mat⟩:=geometry_of_raw a dim k p.order _ _ _ _ _ _ layout
    ⟨prior.ls,space,prior.vs,prior.us,prior.xs,prior.ws⟩ ref.B ref.X ref.W ref.eigenvals ref.u row Z
    prior.x prior.w prior.nodes prior.right prior.left (raw.trans scalar) ref.hXW ref.hWX ref.hB cap old
  exact ⟨dim,pl,geo,mat⟩
end NLARootIndividualReference
end
