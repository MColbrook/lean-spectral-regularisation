module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentBasisWork
public import SpectralRegularisation.Implementation.RootTerminalNormalizedTrialWork
public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork

@[expose] public section

/-! Match both representations of the terminal rank-one input. The root
finder consumes the original coordinates and unscaled scalar. The subsequent
reference-change code consumes the two normalized columns and scaled core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLARootIndividualCoordinateCall
  NLARootIndividualReference NLAResolventTrueVectors NLARootOldPoleOneColumn
  NLAFFTClientCauchyDenseCanonicalData NLALocalIterationImplicitReference
open scoped Matrix.Norms.L2Operator

theorem recurrent_packed_terminal_inputs {p : Parameters}
    {s dir b f : MachineState} {i : Fin p.n} (ref : TerminalBasis p.n s) (d : Directions p.n s dir i)
    (cl : Columns p.n {b with pc:=0} f) (D : SourceData p.n 1 1) (Z : ℂ)
    (db : D.B=NLARootFirstIndividualPencil.B p.n dir+Z • NLARootFirstIndividualPencil.F p.n dir)
    (dl : D.eigenvals=nodes p.n s) (dx : D.X₀=matrix p.n s 120002) (dw : D.W₀=matrix p.n s 120003)
    (dq : D.Q=column (readVector p.n f.memory (f.indices 128311))) (ds : D.S=column (readVector p.n f.memory (f.indices 128312)))
    (df : D.F=scalarCore (rawScalar f*(f.registers 128320:ℂ)*(f.registers 128321:ℂ))) (sc : rawScalar f=Z)
    (stable : ∀ k∈[110012,110013,120002,120003,120004],f.indices k=dir.indices k)
    (growth : dir.indices 31≤b.indices 31)
    (mem : ∀ j,j<dir.indices 31 → f.memory j=dir.memory j) :
    let g:=packed f
    g.indices 0=p.n ∧ Geometry g ∧ HEq (currentMatrix g) D.B ∧ Located D g := by
  intro g
  have bx : s.indices 120002+2*(p.n*p.n)≤s.indices 31:=by simpa only [Nat.mul_assoc] using ref.live.right
  have bw : s.indices 120003+2*(p.n*p.n)≤s.indices 31:=by simpa only [Nat.mul_assoc] using ref.live.inverse
  have bb : s.indices 120001+2*(p.n*p.n)≤s.indices 31:=by simpa only [Nat.mul_assoc] using ref.live.current
  have lx : dir.indices 120002+2*(p.n*p.n)≤dir.indices 31:=by rw [d.current_X];exact bx.trans d.grows
  have lw : dir.indices 120003+2*(p.n*p.n)≤dir.indices 31:=by rw [d.current_W];exact bw.trans d.grows
  have ln : dir.indices 120004+2*p.n≤dir.indices 31:=by rw [d.current_nodes];exact ref.live.nodes.trans d.grows
  obtain ⟨wp,rp,scaled⟩:=preserved f p.n {b with pc:=0} cl
  have oldmem (j : ℕ) (hj : j<dir.indices 31) : g.memory j=dir.memory j:=
    (wp j (by change j<b.indices 31+2*p.n+2*p.n;omega)).trans (mem j hj)
  have oldx : readMatrix g.memory (dir.indices 120002) p.n=matrix p.n s 120002:=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ lx oldmem).trans
      (old_matrix d _ d.current_X bx)
  have oldw : readMatrix g.memory (dir.indices 120003) p.n=matrix p.n s 120003:=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ lw oldmem).trans
      (old_matrix d _ d.current_W bw)
  have oldl : readVector p.n g.memory (dir.indices 120004)=nodes p.n s:=
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ ln oldmem).trans (old_nodes d ref.live.nodes)
  let u:=readVector p.n dir.memory (dir.indices 110014)
  let v:=readVector p.n dir.memory (dir.indices 110015)
  have xs:=d.spans 110012 (by decide) (by decide)
  have ys:=d.spans 110013 (by decide) (by decide)
  have xc : readVector p.n g.memory (dir.indices 110012)=(matrix p.n s 120003).mulVec u:=
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ xs oldmem).trans d.coordinates_left
  have yc : readVector p.n g.memory (dir.indices 110013)=vecMul v (matrix p.n s 120002):=
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ ys oldmem).trans d.coordinates_right
  obtain ⟨n0,k,_,l,core,y,x,bx,bw,_,endp,_⟩:=packed_words f
  have hn : g.indices 0=p.n:=n0.trans cl.dim
  have en : g.indices 31=b.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
  have big : dir.indices 31≤g.indices 31:=by rw [en];omega
  have rawspan : f.indices 128313+2≤g.indices 31:=by rw [cl.raw,en];change b.indices 31+_+_+2≤_;omega
  have eqB : NLARootFirstIndividualPencil.B p.n dir=matrix p.n s 120001:=old_matrix d _ d.current_B bb
  have eqTrial : D.B=matrix p.n s 120001+Z • rowOuter u v:=by rw [db,eqB];rfl
  have norm:=(eqTrial ▸ D.matrixNorm)
  obtain ⟨geo,hm⟩:=geometry_of_raw g hn k p.order _ _ _ _ _ _
    ⟨l.trans (stable _ (by decide)),core,y.trans (stable _ (by decide)),x.trans (stable _ (by decide)),
      bx.trans (stable _ (by decide)),bw.trans (stable _ (by decide))⟩
    ⟨ln.trans big,rawspan,ys.trans big,xs.trans big,lx.trans big,lw.trans big⟩
    _ _ _ _ u v Z oldx oldw oldl yc xc (rp.trans sc) ref.xw ref.wx ref.diag norm ref.node_norm
  have pg (i : ℕ) (lower : 90000 ≤ i) (bound : i < 128330) : g.indices i=f.indices i:=packed_high _ _ lower bound
  have os (j : ℕ) (hj : j∈[110012,110013,120002,120003,120004]) : g.indices j=dir.indices j:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    apply (pg j (by omega) (by omega)).trans
    apply stable
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hj
  have qpre : f.indices 128311+2*p.n≤b.indices 31+2*p.n+2*p.n:=by rw [cl.qptr];change b.indices 31+_≤_;omega
  have spre : f.indices 128312+2*p.n≤b.indices 31+2*p.n+2*p.n:=by rw [cl.sptr]
  have qp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory qpre wp
  have sp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory spre wp
  refine ⟨hn,geo,eqTrial ▸ hm,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [os _ (by decide),dl];exact oldl
    · rw [pg 128311 (by decide) (by decide),column_words,qp,dq]
    · rw [pg 128314 (by decide) (by decide),core_view,scaled,df]
    · rw [pg 128312 (by decide) (by decide),column_words,sp,ds]
    · rw [os _ (by decide),NLARootInitialCandidateFrames.raw_square,dx];exact oldx
    · rw [os _ (by decide),NLARootInitialCandidateFrames.raw_square,dw];exact oldw
  · rw [os _ (by decide)];exact ln.trans big
  · rw [pg _ (by decide) (by decide),en];omega
  · rw [pg _ (by decide) (by decide),en,cl.scaled]
  · rw [pg _ (by decide) (by decide),en];omega
  · rw [os _ (by decide),Nat.mul_assoc];exact lx.trans big
  · rw [os _ (by decide),Nat.mul_assoc];exact lw.trans big
end NLARootTerminalContinuation
end
