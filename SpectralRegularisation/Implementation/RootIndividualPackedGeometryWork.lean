module

public import SpectralRegularisation.Implementation.RootIndividualRawGeometryWork
public import SpectralRegularisation.Implementation.RootIndividualReferencePackingWork
public import SpectralRegularisation.Implementation.RootIndividualUpdateFrameWork
public import SpectralRegularisation.Implementation.RootIndividualOldCoordinateWordsWork

@[expose] public section

/-! All input spans, matrix identities and root bounds for the next
implicit root computation follow from the actually halted pair update
and the actual coordinate normalizations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLAMatrixMemoryRefinement NLARootIndividualCoordinateCall
open scoped Matrix.Norms.L2Operator
variable {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
  {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
  {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a b f : MachineState} {z : ℂ}
  (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
  {t : ℕ} (ex : execute (pairProgram sch) t {a with pc:=0}=some b) (hh : Halted (pairProgram sch) b)
  (cl : Columns p.n {b with pc:=0} f)

include sch hq h ex hh cl in
theorem packed_geometry (normA : ‖A0‖≤1) :
    let g:=packed f
    g.indices 0=p.n ∧ g.indices 91010=p.L ∧ NLALocalIterationImplicitReference.Geometry g ∧
      HEq (NLALocalIterationImplicitReference.currentMatrix g)
        (NLARootFirstIndividualPencil.B p.n ini+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini) := by
  intro g
  obtain ⟨grow,mem,ind,reg⟩:=update_frame sch hq h ex hh
  obtain ⟨wp,rp,_⟩:=preserved f p.n {b with pc:=0} cl
  have extmem (i : ℕ) (hi : i<a.indices 31) : g.memory i=a.memory i:=by
    have h0:=hi.trans_le grow
    exact (wp i (by change i<b.indices 31+2*p.n+2*p.n;omega)).trans ((cl.memory i (Or.inl h0)).trans (mem i hi))
  obtain ⟨xx,ww,ll,xc,yc,xs,ys⟩:=phase_old_words h g.memory extmem
  have oldptr (i : ℕ) (lower : 90000 ≤ i) (h0 : i < 111000 ∨ 112000 ≤ i) (h1 : i < 127201) :
      f.indices i=a.indices i :=
    (cl.high i lower (Or.inl (by omega))).trans (ind i lower h0 (Or.inl h1))
  have high (i : ℕ) (hi : 79 ≤ i) (lo : i<128320) : f.registers i=a.registers i:=
    (cl.reals i hi (by omega) (by omega)).trans (reg i (by omega))
  obtain ⟨n0,k,_,l,core,y,x,bx,bw,_,endp,level⟩:=packed_words f
  have dim : g.indices 0=p.n:=n0.trans cl.dim
  have lv : g.indices 91010=p.L:=level.trans ((oldptr _ (by decide) (Or.inl (by decide)) (by decide)).trans h.parameters.2.2.2.1.symm)
  have layout : g.indices 15=a.indices 120004 ∧ g.indices 16=f.indices 128313 ∧
      g.indices 17=a.indices 110013 ∧ g.indices 18=a.indices 110012 ∧ g.indices 19=a.indices 120002 ∧
      g.indices 20=a.indices 120003:=by
    exact ⟨l.trans (oldptr _ (by decide) (Or.inr (by decide)) (by decide)),core,
      y.trans (oldptr _ (by decide) (Or.inl (by decide)) (by decide)),x.trans (oldptr _ (by decide) (Or.inl (by decide)) (by decide)),
      bx.trans (oldptr _ (by decide) (Or.inr (by decide)) (by decide)),bw.trans (oldptr _ (by decide) (Or.inr (by decide)) (by decide))⟩
  have ge : g.indices 31=b.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
  have rr : f.indices 128313=b.indices 31+2*p.n+2*p.n:=cl.raw
  have fg : a.indices 31 ≤ g.indices 31:=by rw [ge];omega
  have cr : f.indices 128313+2 ≤ g.indices 31:=by rw [ge,rr];omega
  let r:=dirPencil h.prior.prior.direction.reference
  let row:=readVector p.n dirs.memory (dirs.indices 110015)
  let Z:=(p.radius:ℂ)*z
  have sc : rawScalar f=Z:=by
    unfold rawScalar
    rw [high 127040 (by decide) (by decide),high 127041 (by decide) (by decide)]
    exact h.scalar
  have ed:=phase_directions h
  have eqB : NLARootFirstIndividualPencil.B p.n ini+Z • NLARootFirstIndividualPencil.F p.n ini=
    r.B+Z • rowOuter r.u row:=by rw [ed.1,ed.2];rfl
  have norm := (phase_geometry h normA).2.1
  change ‖NLARootFirstIndividualPencil.B p.n ini+Z • NLARootFirstIndividualPencil.F p.n ini‖≤2 at norm
  rw [eqB] at norm
  obtain ⟨geo,hm⟩:=geometry_of_raw g dim k p.order _ _ _ _ _ _ layout
    ⟨h.reference.nodes_span.trans fg,cr,ys.trans fg,xs.trans fg,h.reference.x_span.trans fg,h.reference.w_span.trans fg⟩
    r.B r.X r.W r.eigenvals r.u row Z xx ww ll yc xc (rp.trans sc) r.hXW r.hWX r.hB norm
    h.prior.prior.direction.reference.node_norm
  refine ⟨dim,lv,geo,?_⟩
  rw [show NLARootFirstIndividualPencil.B p.n ini+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini=_ from eqB]
  exact hm

end NLARootIndividualReference
end
