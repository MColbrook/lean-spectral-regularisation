module

public import SpectralRegularisation.Implementation.RootBatchFastCountLowFrameWork
public import SpectralRegularisation.Implementation.RootBatchCandidateAfterCountWork
public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork

@[expose] public section

/-! The accepted return starts with the actual fast flag count. If its
published count is at most m, run the reference correction from that same
terminal RAM state. Read the resulting basis, inverse, and matched query
nodes back from the returned RAM. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLARootGeneralGenerator NLARootLocalStagePotential NLASpectralBounds NLAMatrixVectorNormBridge
  NLAFFTClientResolventStoredSourceData NLAFFTClientStoredCandidatePrefix NLAFFTClientCauchyDenseCanonicalData
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator Classical

def countedCorrection {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram fastCountProgram (sourceCorrectionProgram sch)

theorem fast_counted_return {q R r s lambda qp F S query X W B : ℕ} (p : Parameters)
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (D : SourceData p.n r s)
    (z : Fin p.n→ℂ) (pick : Selected D z) (U V : Fin p.n→ℝ) (a : MachineState) (pc : a.pc=0)
    (inputs : NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (stored : Stored D lambda qp F S X W a) (live : Live p.n r s lambda qp F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hp : 0≤η) (ho : η≤1)
    (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (indexQuery : a.indices 114001=query)
    (words : ∀ i : Fin p.n,NLAPolynomialDegree.readComplex a.memory (a.indices 114001) i.val=z i)
    (ars : a.indices 114002+2*p.n≤a.indices 31) (bls : a.indices 114003+2*p.n≤a.indices 31)
    (scale : a.registers 114001=4*M p)
    (alpha : ∀ i : Fin p.n,a.memory (a.indices 114002+2*i.val)=U i/‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2)
    (beta : ∀ i : Fin p.n,a.memory (a.indices 114003+2*i.val)=V i)
    (right : ∀ i,squaredNormEstimate (U i) ‖sourceRight D (z i) (pick.rc i)‖)
    (left : ∀ i,squaredNormEstimate (V i) ‖sourceLeft D (z i) (pick.lr i)‖) :
    let score:=estimatedRatio D z pick U V a
    let flags:=(markedLabels score (M p)).toFinset
    ∃ (t : ℕ) (b : MachineState),execute fastCountProgram t a=some b ∧ Halted fastCountProgram b ∧
      t≤5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1) ∧ b.indices 114013=flags.card ∧
      (∀ i : Fin p.n,NLAPolynomialDegree.readComplex b.memory (b.indices 114011) i.val=((score i)^2:ℝ)) ∧
      ∀ m : ℕ,b.indices 114013≤m → ∃ (u : ℕ) (f : MachineState),
        execute (sourceCorrectionProgram sch) u {b with pc:=0}=some f ∧ Halted (sourceCorrectionProgram sch) f ∧
        execute (countedCorrection sch) (t+1+u) a=some (relocateState fastCountProgram.length f) ∧
        Halted (countedCorrection sch) (relocateState fastCountProgram.length f) ∧
        p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,trueRatio D i≤16*M p ∧
          ‖basisProjector (rawMatrix f.memory (f.indices 129011) p.n p.n)
            (rawMatrix f.memory (bank f 45) p.n p.n) i‖ / nearestGap (vectorWords p.n f.memory query) i<24*M p ∧
          ‖basisProjector (rawMatrix f.memory (f.indices 129011) p.n p.n)
            (rawMatrix f.memory (bank f 45) p.n p.n) i‖ / nearestGap (vectorWords p.n f.memory query) i<Q p := by
  intro score flags
  have mp : 0≤M p:=by
    have rr:=p.radius_positive
    unfold M
    positivity
  have near (i : Fin p.n) : ‖z i-D.μ i‖≤D.H⁻¹^(60*p.n):=
    (fine i).trans (NLASourceDiagonalisationAccuracy.source_radius_100_le_60 D η hp ho)
  have inj := corrected_labels_injective D z η ho fine
  have span : a.indices 114001+2*p.n≤a.indices 31:=by rw [indexQuery,inputs.B_eq];exact live.query
  obtain ⟨t,b,run,halt,clock,front,_,cnt,vals,mem,_,_⟩:=
    fast_count_from_normalized_words D z pick near inj U V a (M p) mp pc inputs.n_eq span ars bls scale words alpha beta right left
  have nd : (markedLabels score (M p)).Nodup:=List.Nodup.filter _ (List.nodup_finRange p.n)
  have card : b.indices 114013=flags.card:=by
    change b.indices 114013=(markedLabels score (M p)).toFinset.card
    rw [List.toFinset_card_of_nodup nd]
    exact cnt
  have observed (i : Fin p.n) : i∈flags ↔ 4*M p<score i:=by simp [flags,markedLabels]
  refine ⟨t,b,run,halt,clock,card,fun i=>(vals i).1,?_⟩
  intro m few
  have upper : flags.card≤m:=by rwa [←card]
  have positive (i : Fin p.n) : 0<NLAFastL1Nearest.gap p.n a.memory (a.indices 114001) i.val:=
    (approximate_taxicab_score D z pick near inj a.memory (a.indices 114001) words i (U i) (V i) (right i) (left i)).1
  have ports:=fast_count_low_ports a pc inputs.n_eq p.order span ars bls positive run halt
  have growing : B≤b.indices 31:=by rw [front,inputs.B_eq];omega
  have keep : Prefix B a b:=fun x hx=>mem x (Or.inl (by rwa [inputs.B_eq]))
  obtain ⟨newInputs,newStored,newLive,newWords⟩:=candidate_after_count D a b inputs stored live ports growing keep
  have qr : vectorWords p.n b.memory query=z:=by
    rw [newWords]
    funext j
    exact indexQuery ▸ words j
  have hb (j : Fin p.n) : ‖vectorWords p.n b.memory query j-D.μ j‖≤η*D.H⁻¹^(100*p.n):=by rw [qr];exact fine j
  obtain ⟨u,f,correct,hcorrect,adopted⟩:=corrected_retained_execution p sch hq D {b with pc:=0} rfl
    newInputs newStored newLive oldSimple η hp ho hb score flags upper observed (fun i=>(vals i).2.1)
  exact ⟨u,f,correct,hcorrect,execute_sequence _ _ _ _ _ _ _ run halt correct,halted_sequence _ _ _ hcorrect,adopted⟩

end NLARootBatch
end
