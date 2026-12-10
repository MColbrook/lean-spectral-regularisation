module

public import SpectralRegularisation.Implementation.RootIndividualCandidateDataWork
public import SpectralRegularisation.Implementation.RootIndividualPackedGeometryWork
public import SpectralRegularisation.Implementation.RootIndividualNormalizedSourceWork

@[expose] public section

/-! The general correction program consumes the normalized arrays and
complex core written by this particular first-individual execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootLocalStagePotential
  NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate NLARootLiteralFirstSelection
  NLARootIndividualCoordinateCall NLARootOldPoleOneColumn NLAResolventTrueVectors NLAMatrixMemoryRefinement
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

theorem column_words (n ptr : ℕ) (mem : ℕ→ℝ) :
    rawMatrix mem ptr n 1=column (readVector n mem ptr) := by
  ext i j
  have hj : j.val=0:=by omega
  change NLAPolynomialDegree.readComplex mem ptr (i.val*1+j.val)=_
  rw [hj,mul_one,add_zero]
  rfl

theorem core_view (ptr : ℕ) (mem : ℕ→ℝ) :
    rawMatrix mem ptr 1 1=scalarCore (NLAPolynomialDegree.readComplex mem ptr 0) := by
  ext i j
  have hi : i.val=0:=by omega
  have hj : j.val=0:=by omega
  change NLAPolynomialDegree.readComplex mem ptr (i.val*1+j.val)=_
  rw [hi,hj,zero_mul,zero_add]
  rfl

theorem packed_located {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a b f : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    {t : ℕ} (ex : execute (pairProgram sch) t {a with pc:=0}=some b) (hh : Halted (pairProgram sch) b)
    (cl : Columns p.n {b with pc:=0} f) (D : SourceData p.n 1 1)
    (dx : D.X₀=matrix p.n dirs 120002) (dw : D.W₀=matrix p.n dirs 120003) (dl : D.eigenvals=nodes p.n dirs)
    (dq : D.Q=column (readVector p.n f.memory (f.indices 128311))) (ds : D.S=column (readVector p.n f.memory (f.indices 128312)))
    (df : D.F=scalarCore (rawScalar f*(f.registers 128320:ℂ)*(f.registers 128321:ℂ))) :
    Located D (packed f) := by
  let g:=packed f
  obtain ⟨grow,mem,ind,_⟩:=update_frame sch hq h ex hh
  obtain ⟨wp,_,scaled⟩:=preserved f p.n {b with pc:=0} cl
  have e (i : ℕ) (hi : i<a.indices 31) : g.memory i=a.memory i:=by
    have h0:=hi.trans_le grow
    exact (wp i (by change i<b.indices 31+2*p.n+2*p.n;omega)).trans ((cl.memory i (Or.inl h0)).trans (mem i hi))
  obtain ⟨xx,ww,ll,_⟩:=phase_old_words h g.memory e
  have pg (i : ℕ) (lower : 90000 ≤ i) (bound : i < 128330) : g.indices i=f.indices i:=
    packed_high f i lower bound
  have old (i : ℕ) (lower : 112000 ≤ i) (bound : i < 127201) : g.indices i=a.indices i:=
    (pg i (by omega) (by omega)).trans ((cl.high i (by omega) (Or.inl (by omega))).trans
      (ind i (by omega) (Or.inr lower) (Or.inl bound)))
  have l0:=old 120004 (by decide) (by decide)
  have x0:=old 120002 (by decide) (by decide)
  have w0:=old 120003 (by decide) (by decide)
  have q0:=pg 128311 (by decide) (by decide)
  have s0:=pg 128312 (by decide) (by decide)
  have f0:=pg 128314 (by decide) (by decide)
  have endp:=(packed_words f).2.2.2.2.2.2.2.2.2.2.1
  have en : g.indices 31=b.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
  have big : a.indices 31 ≤ g.indices 31:=by rw [en];omega
  have qpre : f.indices 128311+2*p.n ≤ b.indices 31+2*p.n+2*p.n:=by rw [cl.qptr];change b.indices 31+_≤_;omega
  have spre : f.indices 128312+2*p.n ≤ b.indices 31+2*p.n+2*p.n:=by rw [cl.sptr]
  have qp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory qpre wp
  have sp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory spre wp
  change Located D g
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [l0,dl];exact ll
  · rw [q0,column_words,qp,dq]
  · rw [f0,core_view,scaled,df]
  · rw [s0,column_words,sp,ds]
  · rw [x0,NLARootInitialCandidateFrames.raw_square,dx];exact xx
  · rw [w0,NLARootInitialCandidateFrames.raw_square,dw];exact ww
  · rw [l0];exact h.reference.nodes_span.trans big
  · rw [q0,en];omega
  · rw [f0,en,cl.scaled]
  · rw [s0,en];omega
  · rw [x0,Nat.mul_assoc];exact h.reference.x_span.trans big
  · rw [w0,Nat.mul_assoc];exact h.reference.w_span.trans big

end NLARootIndividualReference
end
