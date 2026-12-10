module

public import SpectralRegularisation.Implementation.RootNormalizedSecondCoordinateSourceWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPairNormalizeWork
public import SpectralRegularisation.Implementation.RootIndividualRoundBasisWindowWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCoordinateDataWork
public import SpectralRegularisation.Implementation.RootRepeatedCoordinateSourceDataWork
public import SpectralRegularisation.Implementation.RootRepeatedPairAndNormalizeWork
public import SpectralRegularisation.Implementation.RootActualRepeatedCoordinateBoundsWork
public import SpectralRegularisation.Implementation.RootRepeatedFittedBasisCapsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open Polynomial NLAResolventTrueVectors NLARootFirstIndividualUpdate NLARootOldPoleOneColumn
open NLARootIndividualCoordinateCall NLAMatrixMemoryRefinement NLARootRecurrentPhase NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

/-- normalized_second_source for the reference retained at an arbitrary iteration. -/
theorem round_normalized_source {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {p : Parameters} {A base : CMatrix p.n} {b r f g phase : MachineState}
    {round : ℕ} {y : ℂ} {k Ab : ℕ}
    (h : RoundObservation p A base round b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (normA : ‖A‖≤1)
    (norms : NLARootTerminalContinuation.InstalledNorms p b)
    (fr : UpdateFrame p.n g phase) (cs : phase.indices 126020+2*p.n≤phase.indices 31)
    (cy : readVector p.n phase.memory (phase.indices 126020)=(fun i=>star (readVector p.n g.memory (g.indices 110013) i)))
    (scalar : (⟨phase.registers 127040,phase.registers 127041⟩:ℂ)=(p.radius:ℂ)*y) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    ∃ (a c : ℕ) (tr final : MachineState) (D : SourceData p.n 1 1),
      execute (NLARootFirstIndividualUpdate.pairProgram sch) a {phase with pc:=0}=some tr ∧
      Halted (NLARootFirstIndividualUpdate.pairProgram sch) tr ∧
      execute allocated c {tr with pc:=0}=some final ∧ Halted allocated final ∧
      a≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      c≤27+2*NLAVectorNormalizationProgram.clock p.n ∧ Columns p.n {tr with pc:=0} final ∧
      D.B=readMatrix final.memory (final.indices 127205) p.n ∧
      D.eigenvals=physicalValues p.n b ∧ D.X₀=physicalX p.n b ∧ D.W₀=physicalW p.n b ∧
      D.Q=column (readVector p.n final.memory (final.indices 128311)) ∧ D.S=column (readVector p.n final.memory (final.indices 128312)) ∧
      D.F=scalarCore (((⟨final.registers 127040,final.registers 127041⟩:ℂ)*(final.registers 128320:ℂ))*(final.registers 128321:ℂ)) ∧
      rawScalar final=(p.radius:ℂ)*y ∧ D.H=H p ∧ D.B=(phasePoint p x F F y).B ∧
      readMatrix tr.memory (tr.indices 111013) p.n=(phasePoint p x F F y).E ∧
      phase.indices 31≤tr.indices 127205 ∧ tr.indices 127205+2*(p.n*p.n)≤tr.indices 111013 ∧ tr.indices 111013+2*(p.n*p.n)≤tr.indices 31 ∧
      (∀ j,j < phase.indices 31 → tr.memory j=phase.memory j) ∧
      (∀ (i : ℕ), 90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → tr.indices i=phase.indices i) :=by
  intro F x chosen
  obtain ⟨a,c,tr,last,ex,hx,ec,hc,ca,cc,cl,left,right,reg,back,s1,s2,mem,ix,mb,me⟩:=
    round_pair_and_normalize sch hq h frame res wt fr cs cy y scalar
  let scaleQ:=last.registers 128320
  let scaleS:=last.registers 128321
  let ref:=roundPencil h g
  let row:=readVector p.n g.memory (g.indices 110015)
  have Qw : normalizedColumn (ref.W.mulVec ref.u) scaleQ=column (readVector p.n last.memory (last.indices 128311)):=by
    ext i j
    change _=readVector p.n last.memory (last.indices 128311) i
    rw [cl.qdata]
    change (ref.W.mulVec ref.u i)/(scaleQ:ℂ)=readVector p.n tr.memory _ i/_
    rw [left]
  have Sw : normalizedRow (Matrix.vecMul row ref.X) scaleS=column (readVector p.n last.memory (last.indices 128312)):=by
    ext i j
    change _=readVector p.n last.memory (last.indices 128312) i
    rw [cl.sdata]
    change star ((Matrix.vecMul row ref.X i)/(scaleS:ℂ))=readVector p.n tr.memory _ i/_
    rw [right]
    simp [scaleS,ref,row]
  obtain ⟨xc,wc,_⟩:=round_sharp_coordinates h norms
  obtain ⟨xx,ww⟩:=repeated_basis_caps p _ _ xc wc
  obtain ⟨D,de,nodes,DX,DW,dq,ds,df,dh,_⟩:=round_coordinate_data h flag acc frame res wt normA
    scaleQ scaleS cl.aa cl.bb xx ww chosen (Qw ▸ cl.qwindow) (Sw ▸ cl.swindow)
  have si : last.indices 127205=tr.indices 127205:=cl.high _ (by decide) (Or.inl (by decide))
  have bs : tr.indices 127205+2*(p.n*p.n)≤tr.indices 31:=by omega
  have md:=NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ tr.memory last.memory bs (fun i hi=>cl.memory i (Or.inl hi))
  have rr (i : ℕ) (ig : 79 ≤ i) (ne1 : i≠128320) (ne2 : i≠128321) : last.registers i=phase.registers i:=
    (cl.reals i ig ne1 ne2).trans (reg i (by omega))
  refine ⟨a,c,tr,last,D,ex,hx,ec,hc,ca,cc,cl,?_,nodes,DX,DW,dq.trans Qw,ds.trans Sw,?_,?_,dh,de,me,back,s1,s2,mem,ix⟩
  · rw [si,md,mb];exact de
  · rw [rr 127040 (by decide) (by decide) (by decide),rr 127041 (by decide) (by decide) (by decide),scalar]
    exact df
  · unfold rawScalar
    rw [rr 127040 (by decide) (by decide) (by decide),rr 127041 (by decide) (by decide) (by decide)]
    exact scalar
end NLARootIndividualReference
end
