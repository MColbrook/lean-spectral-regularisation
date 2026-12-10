module

public import SpectralRegularisation.Implementation.RootIndividualAllocatedCoordinatesWork
public import SpectralRegularisation.Implementation.RootIndividualPostupdateCoordinatesWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseSourceWork

@[expose] public section

/-! The two physically normalized columns now supply the source
certificate for the matrix at the first update's public working address.
Its norm windows are obtained by execution on the selected directions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain
  NLARootFirstIndividualUpdate NLAMatrixMemoryRefinement NLARootIndividualCoordinateCall
  NLARootOldPoleOneColumn NLAResolventTrueVectors NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
open scoped BigOperators Matrix.Norms.L2Operator

theorem normalized_source {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    ∃ (u v : ℕ) (b f : MachineState) (D : SourceData p.n 1 1),
      execute (pairProgram sch) u {a with pc:=0}=some b ∧ Halted (pairProgram sch) b ∧
      execute NLARootIndividualCoordinateCall.allocated v {b with pc:=0}=some f ∧ Halted NLARootIndividualCoordinateCall.allocated f ∧
      u≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      v≤27+2*NLAVectorNormalizationProgram.clock p.n ∧ Columns p.n {b with pc:=0} f ∧
      D.B=readMatrix f.memory (f.indices 127205) p.n ∧
      D.X₀=NLARootLiteralFirstSelection.matrix p.n dirs 120002 ∧
      D.W₀=NLARootLiteralFirstSelection.matrix p.n dirs 120003 ∧
      D.eigenvals=NLARootLiteralFirstSelection.nodes p.n dirs ∧
      D.Q=column (readVector p.n f.memory (f.indices 128311)) ∧ D.S=column (readVector p.n f.memory (f.indices 128312)) ∧
      D.F=scalarCore (((⟨f.registers 127040,f.registers 127041⟩:ℂ)*(f.registers 128320:ℂ))*(f.registers 128321:ℂ)) ∧
      D.H=H p ∧ D.B=NLARootFirstIndividualPencil.B p.n ini+
        ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini := by
  obtain ⟨u,b,eu,hu,cu,dim,ls,rs,lword,rword,reg,mem,hi,span,espan,mB,_⟩:=coordinate_postupdate sch hq h
  obtain ⟨_,_,left,right,nz⟩:=phase_coordinate_inputs h
  let c:={b with pc:=0}
  let ref:=dirPencil h.prior.prior.direction.reference
  let row:=readVector p.n dirs.memory (dirs.indices 110015)
  obtain ⟨v,f,ev,hv,cv,cl⟩:=allocated_columns c rfl p.n dim (by have:=p.order;omega) ls rs
    (by change ∀ _, _;intro i;change readVector p.n b.memory _ i≠0 ∧ readVector p.n b.memory _ i≠0
        rw [lword,rword];exact nz i)
  let scaleQ:=f.registers 128320
  let scaleS:=f.registers 128321
  have Qw : normalizedColumn (ref.W.mulVec ref.u) scaleQ=column (readVector p.n f.memory (f.indices 128311)):=by
    ext i j
    change _=readVector p.n f.memory (f.indices 128311) i
    rw [cl.qdata]
    change (ref.W.mulVec ref.u i)/(scaleQ:ℂ)=readVector p.n b.memory _ i/_
    rw [lword,left]
  have Sw : normalizedRow (Matrix.vecMul row ref.X) scaleS=column (readVector p.n f.memory (f.indices 128312)):=by
    ext i j
    change _=readVector p.n f.memory (f.indices 128312) i
    rw [cl.sdata]
    change star ((Matrix.vecMul row ref.X i)/(scaleS:ℂ))=readVector p.n b.memory _ i/_
    rw [rword,right]
    simp [scaleS,ref,row]
  obtain ⟨D,de,nodes,xx,ww,dq,ds,df,dh,_⟩:=phase_coordinate_source h normA scaleQ scaleS cl.aa cl.bb
    (Qw ▸ cl.qwindow) (Sw ▸ cl.swindow)
  have si : f.indices 127205=b.indices 127205:=cl.high _ (by decide) (Or.inl (by decide))
  have bs : b.indices 127205+2*(p.n*p.n)≤b.indices 31:=by omega
  have md:=NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ b.memory f.memory bs (fun i hi=>cl.memory i (Or.inl hi))
  have rr (i : ℕ) (ig : 79 ≤ i) (ne1 : i≠128320) (ne2 : i≠128321) : f.registers i=a.registers i:=
    (cl.reals i ig ne1 ne2).trans (reg i (by omega))
  refine ⟨u,v,b,f,D,eu,hu,ev,hv,cu,cv,cl,?_,xx,ww,nodes,dq.trans Qw,ds.trans Sw,?_,dh,de⟩
  · rw [si,md,mB];exact de
  · rw [rr 127040 (by decide) (by decide) (by decide),rr 127041 (by decide) (by decide) (by decide),h.scalar]
    exact df

end NLARootIndividualReference
end
