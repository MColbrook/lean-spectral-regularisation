module

public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyCanonicalFrozenAdvanceWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenBatchChildWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenScoreGuardWork
public import SpectralRegularisation.Implementation.RootGeneralPhysicalReentryWork
public import SpectralRegularisation.Implementation.RootAdvanceBasisWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralGenerator NLARootGeneralCandidate NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
  NLARootReferenceSavedPointers NLARootBatch NLARootLocalStagePotential NLASpectralBounds
open NLAFFTClientStoredCandidateMatrixPrefix
open NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLASourceDiagonalisationAccuracy 
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

structure FrozenInstalled (p:Parameters) (A:CMatrix p.n) (score:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (s:MachineState):Prop where
  dimension:s.indices 0=p.n
  span:s.indices 120001+2*(p.n*p.n)≤s.indices 31
  close:‖matrix p.n s 120001-A‖<p.delta/3
  inverse:matrix p.n s 120002*matrix p.n s 120003=1 ∧ matrix p.n s 120003*matrix p.n s 120002=1
  diagonalization:matrix p.n s 120001=matrix p.n s 120002*diagonal (nodes p.n s)*matrix p.n s 120003
  injective:Function.Injective (nodes p.n s)
  threshold:s.registers 114001=4*M p
  scores:∀ i:Fin p.n,scoreWord s i=(score i)^2
  count:s.indices 114013=flags.card
  cap:∀ i:Fin p.n,i∉flags → ‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖≤Q p*nearestGap (nodes p.n s) i

/-- The real post-correction data satisfy the original frozen-label child
interface, including the projector estimate at each new nearest gap. -/
theorem installed_frozen_packet {q R r s m lambda qp F S query X W B:ℕ} (p:Parameters)
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (trial proxy:ℕ) (ht:trial≤140000) (hp:proxy≤140000) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    (D:SourceData p.n r s) (a:MachineState) (inp:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (st:Stored D lambda qp F S X W a) (live:Live p.n r s lambda qp F S query X W B) (inj:Function.Injective D.eigenvals)
    (η:ℝ) (hη:0≤η) (hu:η≤1) (fine:∀ i,‖vectorWords p.n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (score:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (count:flags.card≤m)
    (observed:∀ i,i∈flags ↔ 4*M p<score i) (accuracy:∀ i,trueRatio D i/4≤score i)
    (trialData:rawMatrix a.memory (a.indices trial) p.n p.n=D.B)
    (trSpan:a.indices trial+2*p.n*p.n≤B) (prSpan:a.indices proxy+2*p.n*p.n≤B)
    (scoreSpan:a.indices 114011+2*p.n≤B) (bad:a.indices 114013=flags.card)
    (threshold:a.registers 114001=4*M p)
    (words:∀ i:Fin p.n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((score i)^2:ℝ))
    (A:CMatrix p.n) (budget:‖D.B-A‖+η<p.delta/3):
    ∃ (u:ℕ) (f:MachineState),execute (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) u {a with pc:=0}=some f ∧
      Halted (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) f ∧
      (u:ℝ)≤40+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r s)+cofactorWeight p.n (max r s)) ∧
      Prefix B a f ∧ f.registers 90000=a.registers 90000 ∧ FrozenInstalled p A score flags f:=by
  obtain ⟨u,f,run,halt,clock,pref,tol,cut,badword,ptr,actual,nw,span,queryEq,proxyEq,wx,xw,diag,rank,tiny,disc,card,ratios⟩:=
    guarded_frozen_advance p sch hq trial proxy ht hp adopt D a inp st live inj η hη hu fine score flags count observed accuracy
      trialData trSpan prSpan scoreSpan bad threshold words
  have mat (k:ℕ):matrix p.n f k=rawMatrix f.memory (f.indices k) p.n p.n:=NLARootInstalledArrayViews.matrix_words f _ _
  have vz:nodes p.n f=vectorWords p.n f.memory (f.indices 120004):=rfl
  have vq:nodes p.n f=vectorWords p.n a.memory query:=by
    rw [vz,queryEq]
    exact nodeVector_prefix B query p.n a f pref live.query
  have simple:Function.Injective (nodes p.n f):=by rw [vq];exact corrected_labels_injective D _ η hu fine
  have close:‖matrix p.n f 120001-A‖<p.delta/3:=by
    have ex:=operatorNorm_le_frobeniusSqrt (rawMatrix f.memory (f.indices 120001) p.n p.n-D.B)
    rw [mat]
    calc
      _ = ‖(rawMatrix f.memory (f.indices 120001) p.n p.n-D.B)+(D.B-A)‖:=by congr 1;abel
      _ ≤ ‖rawMatrix f.memory (f.indices 120001) p.n p.n-D.B‖+‖D.B-A‖:=norm_add_le _ _
      _ < _:=by linarith only [ex,tiny,budget]
  refine ⟨u,f,run,halt,clock,pref,tol,nw,by simpa only [Nat.mul_assoc] using span.le,close,?_,?_,simple,cut,?_,badword,?_⟩
  · rw [mat 120002,mat 120003]
    exact ⟨xw,wx⟩
  · rw [mat 120001,mat 120002,mat 120003,vz]
    exact diag
  · intro i
    exact congrArg Complex.re (actual i)
  · intro i hi
    have gap:0<nearestGap (nodes p.n f) i:=(nearestGap_positive_attained_minimum _ simple i (fin_has_other_index D.dimension i)).1
    have ratio:‖basisProjector (matrix p.n f 120002) (matrix p.n f 120003) i‖/nearestGap (nodes p.n f) i<Q p:=by
      rw [mat 120002,mat 120003,vz]
      exact (ratios i (Finset.mem_compl.mpr hi)).2.2
    exact ((div_lt_iff₀ gap).mp ratio).le
end NLARootReferenceContinuation
end
