module

public import SpectralRegularisation.Implementation.RootTerminalLoopPackingWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPackingSuffixWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSourceWork
public import SpectralRegularisation.Implementation.RootTerminalActualRecurrentSourceWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPackedInputsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPencilNormPortsWork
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

open NLARootRecurrentSelector NLARootInstalledArrayViews


theorem loop_packing_tariff {p : Parameters} {A0 base trial proxy : CMatrix p.n} {stepIndex : ℕ}
    {installed s dir b : MachineState} {i : Fin p.n} {Ab : ℕ} {z c0 : ℂ}
    (seed : TerminalSeed p A0 base) (ledger : TerminalLedger p base stepIndex ⟨physicalB p.n installed,physicalE p.n installed⟩)
    (mat : Materialized p trial proxy installed) (spans : NLARootReferenceContinuation.StoredSpans p.n installed.indices)
    (norms : InstalledNorms p installed) (frame : Frame installed s) (d : Directions p.n s dir i)
    (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
      (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) Ab c0 z)
    (gain : potential p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩+1≤
      potential p (phasePoint p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
        (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) z))
    (avoid : ∀ j,¬(NLARootFirstIndividualPencil.B p.n dir+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir).charpoly.IsRoot (nodes p.n s j))
    (carry : NormalizationPorts p.n p.L dir b) (scalar : rawScalar b=(p.radius:ℂ)*z)
    (bs : b.indices 127205+2*(p.n*p.n)≤b.indices 31) (ending : b.indices 111013+2*(p.n*p.n)≤b.indices 31)
    (mb : readMatrix b.memory (b.indices 127205) p.n=NLARootFirstIndividualPencil.B p.n dir+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir)
    (me : readMatrix b.memory (b.indices 111013) p.n=physicalE p.n installed+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) :
    ∃ (ticks : ℕ) (out : MachineState) (D : SourceData p.n 1 1),
      execute recurrentPackingSuffix ticks {b with pc:=0}=some out ∧ Halted recurrentPackingSuffix out ∧
      ticks≤2*NLAVectorNormalizationProgram.clock p.n+96 ∧
      out.indices 0=p.n ∧ out.indices 91010=p.L ∧ NLALocalIterationImplicitReference.Geometry out ∧
      HEq (NLALocalIterationImplicitReference.currentMatrix out) D.B ∧ Located D out ∧
      D.H=H p ∧ Function.Injective D.eigenvals ∧
      out.indices 127205+2*(p.n*p.n)≤out.indices 31 ∧ out.indices 111013+2*(p.n*p.n)≤out.indices 31 ∧
      D.B=readMatrix out.memory (out.indices 127205) p.n ∧
      D.B=NLARootFirstIndividualPencil.B p.n dir+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir ∧
      readMatrix out.memory (out.indices 111013) p.n=physicalE p.n installed+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir ∧
      out.indices 31=b.indices 31+2*p.n+2*p.n+4 ∧ out.indices 1=1 := by
  let ref:=loop_basis seed ledger mat spans frame
  have dim:=carry.dimension
  have ls : b.indices 110012+2*p.n≤b.indices 31:=by rw [carry.kept _ (by decide)];exact (d.spans _ (by decide) (by decide)).trans carry.grows
  have rs:=carry.conjugate_span
  have lword : readVector p.n b.memory (b.indices 110012)=(matrix p.n s 120003).mulVec (readVector p.n dir.memory (dir.indices 110014)):=by
    rw [carry.kept _ (by decide),NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ (d.spans 110012 (by decide) (by decide)) carry.memory];exact d.coordinates_left
  have rword : readVector p.n b.memory (b.indices 126020)=(fun j=>star (vecMul (readVector p.n dir.memory (dir.indices 110015)) (matrix p.n s 120002) j)):=by
    funext j;exact (carry.conjugate j).trans (congrArg star (congrFun d.coordinates_right j))
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ ref.xw ref.wx i _ _ d.row_lower d.row_upper d.col_lower d.col_upper
  have nz (j : Fin p.n) : readVector p.n b.memory (b.indices 110012) j≠0 ∧ readVector p.n b.memory (b.indices 126020) j≠0:=by
    rw [lword,rword,d.left,d.right]
    exact ⟨(mk.2.2.1 j).1,by simpa using (mk.2.2.1 j).2⟩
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
  obtain ⟨D,db,dl,dx,dw,dq,ds,df,dh⟩:=loop_reference_source p seed ledger mat spans norms frame d ph gain avoid a a' cl.aa cl.bb
    (qu ▸ cl.qwindow) (sv ▸ cl.swindow)
  have stable (k : ℕ) (lo : 90000 ≤ k) (hi : k < 128310) : last.indices k=b.indices k:=cl.high k lo (Or.inl hi)
  have bump (k : ℕ) (lo : 79≤k) (hi : k<128320) : last.registers k=b.registers k := cl.reals k lo (by omega) (by omega)
  have pmat (slot : ℕ) (lo : 90000≤slot) (hi : slot<128310) (span : b.indices slot+2*(p.n*p.n)≤b.indices 31) :
      readMatrix last.memory (last.indices slot) p.n=readMatrix b.memory (b.indices slot) p.n :=
    NLARootLiteralFirstSelection.matrix_prefix p.n slot b last (stable slot lo hi) span (fun j hj=>cl.memory j (Or.inl hj))
  have B0:=(pmat 127205 (by decide) (by decide) (by omega)).trans mb
  have E0:=(pmat 111013 (by decide) (by decide) ending).trans me
  have o (j : ℕ) (hj : j∈[110012,110013,120002,120003,120004]) : last.indices j=dir.indices j:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    apply (stable j (by omega) (by omega)).trans
    apply carry.kept
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have oldmem (j : ℕ) (hj : j<dir.indices 31) : last.memory j=dir.memory j:=
    (cl.memory j (Or.inl (hj.trans_le carry.grows))).trans (carry.memory j hj)
  have sc : rawScalar last=(p.radius:ℂ)*z:=by
    unfold rawScalar
    rw [bump 127040 (by decide) (by decide),bump 127041 (by decide) (by decide)];exact scalar
  have dataf : D.F=scalarCore (rawScalar last*(last.registers 128320:ℂ)*(last.registers 128321:ℂ)):=by rw [sc];exact df
  obtain ⟨hn,geo,hm,loc⟩:=recurrent_packed_terminal_inputs ref d cl D _ db dl dx dw (dq.trans qu) (ds.trans sv)
    dataf sc o carry.grows oldmem
  let g:=packed last
  have lvl : g.indices 91010=p.L:=(packed_high _ _ (by decide) (by decide)).trans ((stable 91010 (by decide) (by decide)).trans carry.level)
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
  let final:=relocateState allocated.length g
  have packEx:=pack_exec last
  have runAll : execute recurrentPackingSuffix (w+1+23) {b with pc:=0}=some final:=
    execute_sequence _ _ _ _ _ _ _ ew hw packEx.1
  refine ⟨_,final,D,runAll,halted_sequence _ _ _ packEx.2,?_,hn,lvl,?_,hm,?_,dh,dl ▸ ref.inj,trialSpan,proxySpan,
    db.trans (trial.trans mb).symm,db,proxy.trans me,stop,(packed_words last).2.1⟩
  · omega
  · exact {geo with}
  · exact {loc with stored:={loc.stored with}}
#print axioms loop_packing_tariff
end NLARootTerminalContinuation
end
