module

public import SpectralRegularisation.Implementation.RootTerminalPackedExecutionWork
public import SpectralRegularisation.Implementation.RootTerminalPackedInputsWork
public import SpectralRegularisation.Implementation.RootTerminalPhaseLevelWork
public import SpectralRegularisation.Implementation.RootTerminalCorrectedGainWork

@[expose] public section

/-! A charged terminal branch with normalized coordinate columns, both
physical matrix outputs and a certificate for rank-one resolvent adoption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLARootIndividualCoordinateCall NLARootIndividualReference NLAResolventTrueVectors NLARootOldPoleOneColumn
  NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator BigOperators

theorem packed_terminal_close {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) (p : Parameters) {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s : MachineState} (h : Result p.n A0 δ seed p s) (flag : s.indices 120190=3) (normA : ‖A0‖≤1) :
    ∃ (ticks : ℕ) (dir out : MachineState) (i : Fin p.n) (Ab bud : ℕ) (z : ℂ) (D : SourceData p.n 1 1),
      execute (packedProgram sch be) ticks {s with pc:=0}=some out ∧ Halted (packedProgram sch be) out ∧
      (ticks:ℝ)≤directionClock p.n p.L+NLARootFirstIndividualPencil.clock p.n+
        NLARootFirstIndividualPhase.clock be p.n Ab bud+58+
        (8*p.n^2+59+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2:ℕ)+
        (2*NLAVectorNormalizationProgram.clock p.n:ℕ) ∧
      (1≤Ab ∧ Ab≤2 ∧ bud≤2*Ab) ∧ Directions p.n s dir i ∧
      out.indices 0=p.n ∧ out.indices 91010=p.L ∧ NLALocalIterationImplicitReference.Geometry out ∧
      HEq (NLALocalIterationImplicitReference.currentMatrix out) D.B ∧ Located D out ∧
      D.H=H p ∧ Function.Injective D.eigenvals ∧ ‖D.B-A0‖<δ/3 ∧
      out.indices 127205+2*(p.n*p.n)≤out.indices 31 ∧ out.indices 111013+2*(p.n*p.n)≤out.indices 31 ∧
      let B:=NLARootFirstIndividualPencil.B p.n dir
      let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
      let proxy:=readMatrix out.memory (out.indices 111013) p.n
      D.B=readMatrix out.memory (out.indices 127205) p.n ∧ D.B=B+E ∧ proxy=E ∧
      ∀ C : CMatrix p.n,frob C≤eta p → (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖(D.B+C).charpoly.discr‖ →
        potential p (corrected ⟨D.B,proxy⟩ C)≥potential p ⟨B,0⟩+1 := by
  obtain ⟨u,dir,m,i,Ab,bud,z,eu,hu,cu,budget,d,level,st,violate,ptr,cs,cword,scalar,ph,avoid,gain⟩:=source_phase_with_level be p h flag
  have ref:=current_reference h.reference d
  have bs : m.indices 120001+2*(p.n*p.n)≤m.indices 31:=by rw [st.b];exact ref.b_span.trans st.grows
  have us : m.indices 110014+2*p.n≤m.indices 31:=by rw [st.u];exact (d.spans _ (by decide) (by decide)).trans st.grows
  have vs : m.indices 110015+2*p.n≤m.indices 31:=by rw [st.v];exact (d.spans _ (by decide) (by decide)).trans st.grows
  obtain ⟨v,b,ev,hv,cv,dim,lo,mid,ending,mem,idx,reg,mb,me⟩:=NLARootTerminalMaterialize.pair_with_frames sch hq m st.dimension bs us vs
  have grow : m.indices 31≤b.indices 31:=by omega
  have ix:=ptr 110012 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨ls,rs,lword,rword,nz⟩:=physical_coordinates h d st ix cs cword ⟨grow,mem,idx,reg⟩
  let c:={b with pc:=0}
  obtain ⟨w,last,ew,hw,cw,cl⟩:=allocated_columns c rfl p.n dim (by have:=p.order;omega) ls rs nz
  let X:=matrix p.n s 120002
  let W:=matrix p.n s 120003
  let U:=readVector p.n dir.memory (dir.indices 110014)
  let V:=readVector p.n dir.memory (dir.indices 110015)
  let a:=last.registers 128320
  let a':=last.registers 128321
  have qu : normalizedColumn (W.mulVec U) a=column (readVector p.n last.memory (last.indices 128311)):=by
    ext j k
    change _=readVector p.n last.memory (last.indices 128311) j
    rw [cl.qdata];exact congrArg (fun t:ℂ=>t/(a:ℂ)) (congrFun lword j).symm
  have sv : normalizedRow (vecMul V X) a'=column (readVector p.n last.memory (last.indices 128312)):=by
    ext j k
    change _=readVector p.n last.memory (last.indices 128312) j
    rw [cl.sdata]
    change star ((vecMul V X j)/(a':ℂ))=readVector p.n b.memory _ j/_
    rw [rword];simp [a',V,X]
  obtain ⟨D,db,dl,dx,dw,dq,ds,df,dh⟩:=terminal_reference_source p h d normA ph avoid a a' cl.aa cl.bb
    (qu ▸ cl.qwindow) (sv ▸ cl.swindow)
  have eqb : NLARootFirstIndividualPencil.B p.n m=NLARootFirstIndividualPencil.B p.n dir :=
    NLARootLiteralFirstSelection.matrix_prefix p.n 120001 dir m st.b ref.b_span st.old_memory
  have eqf : NLARootFirstIndividualPencil.F p.n m=NLARootFirstIndividualPencil.F p.n dir:=by
    unfold NLARootFirstIndividualPencil.F
    rw [st.u,st.v,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ (d.spans 110014 (by decide) (by decide)) st.old_memory,
      NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ (d.spans 110015 (by decide) (by decide)) st.old_memory]
  rw [scalar,eqb,eqf] at mb
  rw [scalar,eqf] at me
  have stable (k : ℕ) (lo : 90000 ≤ k) (hi : k < 128310) : last.indices k=b.indices k:=cl.high k lo (Or.inl hi)
  have bump (k : ℕ) (lo : 79≤k) (hi : k<128320) : last.registers k=m.registers k :=
    (cl.reals k lo (by omega) (by omega)).trans (reg k (by omega))
  have pmat (slot : ℕ) (lo : 90000≤slot) (hi : slot<128310) (span : b.indices slot+2*(p.n*p.n)≤b.indices 31) :
      readMatrix last.memory (last.indices slot) p.n=readMatrix b.memory (b.indices slot) p.n :=
    NLARootLiteralFirstSelection.matrix_prefix p.n slot b last (stable slot lo hi) span (fun j hj=>cl.memory j (Or.inl hj))
  have B0:=(pmat 127205 (by decide) (by decide) (by omega)).trans mb
  have E0:=(pmat 111013 (by decide) (by decide) ending).trans me
  have tr:=execute_sequence _ _ _ _ _ _ _ ev hv ew
  have hal:=halted_sequence (NLARootTerminalMaterialize.program sch) allocated last hw
  let out:=relocateState (sourceProgram be).length (relocateState (NLARootTerminalMaterialize.program sch).length last)
  have oldptr (j : ℕ) (hj : j∈[91010,110012,110013,120002,120003,120004]) : last.indices j=dir.indices j:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    exact (stable j (by omega) (by omega)).trans ((idx j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (ptr j (by omega) (by omega) (by omega) (by omega)))
  have o (j : ℕ) (hj : j∈[110012,110013,120002,120003,120004]) : last.indices j=dir.indices j:=
    oldptr j (List.mem_cons_of_mem _ hj)
  have oldmem (j : ℕ) (hj : j<dir.indices 31) : last.memory j=dir.memory j:=
    (cl.memory j (Or.inl (hj.trans_le (st.grows.trans grow)))).trans
      ((mem j (hj.trans_le st.grows)).trans (st.old_memory j hj))
  have sc : rawScalar last=(p.radius:ℂ)*z:=by
    unfold rawScalar
    rw [bump 127040 (by decide) (by decide),bump 127041 (by decide) (by decide)];exact scalar
  have dataf : D.F=scalarCore (rawScalar last*(last.registers 128320:ℂ)*(last.registers 128321:ℂ)):=by rw [sc];exact df
  obtain ⟨hn,geo,hm,loc⟩:=packed_terminal_inputs h d cl D _ db dl dx dw (dq.trans qu) (ds.trans sv)
    dataf sc o (st.grows.trans grow) oldmem
  let g:=packed last
  have lvl : g.indices 91010=p.L:=(packed_high _ _ (by decide) (by decide)).trans ((oldptr _ (by decide)).trans level)
  have stop : g.indices 31=b.indices 31+2*p.n+2*p.n+4:=(packed_words last).2.2.2.2.2.2.2.2.2.2.1.trans cl.ending
  have preservedB (k : ℕ) (low : 90000≤k) (high : k<128310) (span : b.indices k+2*(p.n*p.n)≤b.indices 31) :
      readMatrix g.memory (g.indices k) p.n=readMatrix b.memory (b.indices k) p.n ∧
        g.indices k+2*(p.n*p.n)≤g.indices 31:=by
    have same : g.indices k=b.indices k:=(packed_high _ _ low (by omega)).trans (stable k low high)
    constructor
    · rw [same]
      apply NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ span
      intro j hj
      exact ((preserved last p.n c cl).1 j (by change j<b.indices 31+2*p.n+2*p.n;omega)).trans (cl.memory j (Or.inl hj))
    · rw [same,stop];omega
  obtain ⟨trial,trialSpan⟩:=preservedB 127205 (by decide) (by decide) (by omega)
  obtain ⟨proxy,proxySpan⟩:=preservedB 111013 (by decide) (by decide) ending
  have normEx : execute (normalizedProgram sch be) (u+1+(v+1+w)) {s with pc:=0}=some out:=execute_sequence _ _ _ _ _ _ _ eu hu tr
  have normH : Halted (normalizedProgram sch be) out:=halted_sequence _ _ _ hal
  let final:=relocateState (normalizedProgram sch be).length g
  have packEx:=pack_exec last
  have runAll : execute (packedProgram sch be) ((u+1+(v+1+w))+1+23) {s with pc:=0}=some final:=
    execute_sequence _ _ _ _ _ _ _ normEx normH packEx.1
  have close : ‖D.B-A0‖<δ/3:=by rw [db];exact (trial_geometry p h d normA ph).1
  refine ⟨_,dir,final,i,Ab,bud,z,D,runAll,halted_sequence _ _ _ packEx.2,?_,budget,d,
    hn,lvl,?_,?_,?_,dh,dl ▸ h.reference.injective,close,trialSpan,proxySpan,db.trans (trial.trans mb).symm,db,proxy.trans me,?_⟩
  · have cr:=(Nat.cast_le (α:=ℝ)).2 cv
    have cs':=(Nat.cast_le (α:=ℝ)).2 cw
    push_cast at cr cs' ⊢
    linarith only [cu,cr,cs']
  · exact {geo with}
  · exact hm
  · exact {loc with stored:={loc.stored with}}
  · intro C small keep
    change _≤potential p (corrected ⟨D.B,readMatrix g.memory (g.indices 111013) p.n⟩ C)
    rw [proxy,me,db]
    rw [db] at keep
    simpa only [phasePoint,zero_add] using corrected_terminal_gain p h flag d violate ph C small keep
end NLARootTerminalContinuation
end
