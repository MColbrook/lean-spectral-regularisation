module

public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork
public import SpectralRegularisation.Implementation.RootProtectedReferenceAdoptionWork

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
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

/-- The original unflagged labels keep the post-correction gap bounds when
the correction reserves its two private pointer slots for any live inputs. -/
theorem protected_frozen_quality {q R r s m lambda qp F S query X W B:ℕ} (p:Parameters)
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (trial proxy:ℕ) (ht:trial≤140000) (hp:proxy≤140000)
    (D:SourceData p.n r s) (a:MachineState) (inp:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (st:Stored D lambda qp F S X W a) (live:Live p.n r s lambda qp F S query X W B) (inj:Function.Injective D.eigenvals)
    (η:ℝ) (hη:0≤η) (hu:η≤1) (fine:∀ i,‖vectorWords p.n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (score:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (count:flags.card≤m)
    (observed:∀ i,i∈flags ↔ 4*M p<score i) (accuracy:∀ i,trueRatio D i/4≤score i)
    : ∃ (v:ℕ) (f:MachineState),execute (protectProgram sch trial proxy) v {a with pc:=0}=some f ∧
      Halted (protectProgram sch trial proxy) f ∧
      let xp:=rawMatrix f.memory (f.indices 129011) p.n p.n
      let wp:=rawMatrix f.memory (bank f 45) p.n p.n
      let z:=vectorWords p.n f.memory query
      p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,trueRatio D i≤16*M p ∧
        ‖basisProjector xp wp i‖/nearestGap z i<24*M p ∧ ‖basisProjector xp wp i‖/nearestGap z i<Q p:=by
  let code:=sourceCorrectionProgram sch
  let savedState:={(saved code trial proxy a) with pc:=0}
  obtain ⟨es,hs,memory0,_,low,_,_⟩:=save_correct code trial proxy a ht hp
  have mem:savedState.memory=a.memory:=memory0
  have ip:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B savedState:=
    ⟨(low 0 (by decide)).trans inp.n_eq,(low 1 (by decide)).trans inp.r_eq,(low 2 (by decide)).trans inp.s_eq,
      (low 15 (by decide)).trans inp.lambda_eq,(low 16 (by decide)).trans inp.Q_eq,(low 17 (by decide)).trans inp.F_eq,
      (low 18 (by decide)).trans inp.S_eq,(low 19 (by decide)).trans inp.z_eq,(low 20 (by decide)).trans inp.X_eq,
      (low 21 (by decide)).trans inp.W_eq,(low 31 (by decide)).trans inp.B_eq⟩
  have stored:Stored D lambda qp F S X W savedState:=source_state_memory st mem
  have near (i:Fin p.n):‖vectorWords p.n savedState.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n):=by rw [mem];exact fine i
  obtain ⟨v,g,eg,hg,quality⟩:=corrected_retained_execution p sch hq D savedState rfl ip stored live inj η hη hu near
    score flags count observed accuracy
  have joined:=execute_sequence (program (saves code trial proxy)) code {a with pc:=0} (saved code trial proxy a) g 3 v es hs eg
  have halted:=halted_sequence (program (saves code trial proxy)) code g hg
  exact ⟨_,_,joined,halted,quality⟩
end NLARootReferenceContinuation
end
