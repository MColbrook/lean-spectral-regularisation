module

public import SpectralRegularisation.Implementation.RootGeneralSourceInverseWork
public import SpectralRegularisation.Implementation.RootGeneralRecoverWWork
public import SpectralRegularisation.Implementation.RootGeneralInverseCorrectionWork

@[expose] public section

/-! End-to-end eigensystem adoption from the actual stored source data and
matched root approximants. The program writes both X and W. The small
correction is characterized by its two executable thin factors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAAuxiliaryCauchyNodes NLAStructuredCorrection NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLABalancedRecoveryStageSequence
  NLARootGeneralGenerator NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy
open scoped Matrix.Norms.L2Operator

def sourceWProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (sourceInverseProgram scheme) (recoverWProgram scheme)

theorem source_w {q R n r s lambda Q F S query X W B : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) (D : SourceData n r s)
    (a : MachineState) (pc : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (fine : ∀ j, ‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    let z:=vectorWords n a.memory query
    ∃ (ticks u : ℕ) (c f : MachineState) (C : Choices D z),
      execute (sourceWProgram scheme) ticks a=some f ∧ Halted (sourceWProgram scheme) f ∧
      execute (NLARootGeneralCandidate.program scheme) u a=some c ∧ ScaledState C c ∧
      let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
      let anchor:=outputEnd g
      let G:=rawMatrix c.memory (c.indices 125022) r n
      let Y:=coordinates D.eigenvals z D.Q G
      let Xp:=rawMatrix f.memory (c.indices 91088) n n
      let Wp:=rawMatrix f.memory (wAddr g anchor) n n
      let V:=rawMatrix f.memory (coordinateInverseAddr n anchor) n n
      let Δ:=(D.X₀*D.Q)*(G*Wp-D.F*(D.Sᴴ*D.W₀))
      ticks ≤ sourceInverseClock q R n r s S query B g+14+recoveryClock q R n anchor+originalWClock q R g anchor ∧
      WBook g anchor W f ∧ OriginalBank n r s lambda Q F S query X W B (c.indices 91088) (c.indices 125022) f ∧
      B ≤ g.front ∧ c.indices 91088+2*n*n ≤ g.front ∧ NLARootGeneralAuxiliaryLayout.Live g ∧
      g.endPtr ≤ anchor ∧ Prefix g.front c f ∧ Prefix B a f ∧ Stored D lambda Q F S X W f ∧ Words g D.eigenvals z D.Q G f ∧
      Xp=D.X₀*Y ∧ V*Y=1 ∧ Y*V=1 ∧ Wp=V*D.W₀ ∧ Wp*Xp=1 ∧ Xp*Wp=1 ∧
      ‖Wp‖ ≤ 2*D.H^(32*n) ∧ Δ=(Xp*diagonal z-D.B*Xp)*Wp ∧ Real.sqrt (frobeniusSquared Δ) ≤ η ∧
      D.B+Δ=Xp*diagonal z*Wp ∧ (D.B+Δ)*Xp=Xp*diagonal z := by
  let z:=vectorWords n a.memory query
  obtain ⟨t,u,c,b,C,eb,hb,ec,good,ct,pb,old,pCB,pAB,grow,_,words,saved,xval,kinv,_⟩:=
    source_inverse scheme hq D a pc inputs stored live oldSimple η hη hη1 fine
  let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
  let G:=rawMatrix c.memory (c.indices 125022) r n
  let b0:={b with pc:=0}
  have bk : Book g b0:=pb.toThinBook.toBook.transfer (fun _ _=>rfl)
  have lv : NLARootGeneralAuxiliaryLayout.Live g :=
    ⟨live.nodes.trans grow,live.query.trans grow,live.q.trans grow,by simpa only [g,Nat.mul_assoc] using good.scaled_live⟩
  have ha : g.endPtr≤outputEnd g := by
    dsimp [outputEnd,leftOutput,lastT,blockT,Layout.rightEnd,Layout.rightBottom,Layout.rightBlock,
      Layout.rightTop,Layout.leftBlock,Layout.leftSum];omega
  have front : g.front≤g.cauchy := by dsimp [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right];omega
  have mid : g.cauchy≤g.endPtr := by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates];omega
  have hi := front.trans (mid.trans ha)
  have coarse : ∀ j, ‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n) := fun j=>(fine j).trans (source_radius_100_le_60 D η hη hη1)
  have guard:=guards_from_accuracy D z oldSimple coarse
  have wb : Words g D.eigenvals z D.Q G b0:=words.transfer lv (fun _ _=>rfl)
  obtain ⟨v,e,ee,he,cv,wbk,pe,ie,_,vi,iv,_,wval⟩:=recover_w scheme hq b0 rfl bk pb.endPtr' old.w
    lv ha (live.w.trans grow) wb guard saved.q kinv
  let f:=relocateState (sourceInverseProgram scheme).length e
  have all:=execute_sequence (sourceInverseProgram scheme) (recoverWProgram scheme) a b e t v eb hb ee
  have low : Prefix B a f:=fun i h=>(pe i (h.trans_le (grow.trans hi))).trans (pAB i h)
  have sf : Stored D lambda Q F S X W f :=
    ⟨(nodeVector_prefix _ _ _ _ _ low live.nodes).trans stored.nodes,(rawMatrix_prefix _ _ _ _ _ _ low live.q).trans stored.q,
      (rawMatrix_prefix _ _ _ _ _ _ low live.f).trans stored.f,(rawMatrix_prefix _ _ _ _ _ _ low live.leftFactor).trans stored.leftFactor,
      (rawMatrix_prefix _ _ _ _ _ _ low live.x).trans stored.x,(rawMatrix_prefix _ _ _ _ _ _ low live.w).trans stored.w⟩
  have span : c.indices 91088+2*n*n≤g.front := by simpa only [Nat.mul_assoc] using good.basis_live
  have xf : rawMatrix f.memory (c.indices 91088) n n=NLAMatrixMemoryRefinement.readMatrix c.memory (c.indices 91088) n :=
    (rawMatrix_prefix _ _ _ _ b0 f pe (span.trans hi)).trans
      ((rawMatrix_prefix _ _ _ _ c b pCB span).trans (NLARootInitialCandidateFrames.raw_square _ _ _))
  have xb : rawMatrix f.memory (c.indices 91088) n n=D.X₀*coordinates D.eigenvals z D.Q G :=
    (rawMatrix_prefix _ _ _ _ b0 f pe (span.trans hi)).trans xval
  let V:=rawMatrix f.memory (coordinateInverseAddr n (outputEnd g)) n n
  have wf : rawMatrix f.memory (wAddr g (outputEnd g)) n n=V*D.W₀ := by
    change rawMatrix e.memory _ _ _=_
    rw [wval]
    exact congrArg (V*·) saved.w
  have result:=output_correction D z good η hη hη1 fine guard.apart V vi
  refine ⟨_,u,c,f,C,all,halted_sequence _ _ _ he,ec,good,?_,wbk.transfer (fun _ _=>rfl),
    old.transfer (fun i h=>ie i (by omega)),grow,span,lv,ha,
    (fun i h=>(pe i (h.trans_le hi)).trans (pCB i h)),low,sf,wb.transfer lv (fun x h=>pe x (h.trans_le (mid.trans ha))),
    xb,vi,iv,wf,?_⟩
  · change t ≤ sourceInverseClock q R n r s S query B g at ct
    change v ≤ 13+recoveryClock q R n (outputEnd g)+originalWClock q R g (outputEnd g) at cv
    change t+1+v ≤ sourceInverseClock q R n r s S query B g+14+
      recoveryClock q R n (outputEnd g)+originalWClock q R g (outputEnd g)
    omega
  · rw [wf,xf]
    exact result

end NLARootGeneralInverse
end
