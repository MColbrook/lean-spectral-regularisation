module

public import SpectralRegularisation.Implementation.RootBatchCountOriginalNormWordsWork
public import SpectralRegularisation.Implementation.RootBatchFastGuardedReturnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootLocalStagePotential NLASpectralBounds
  NLAMatrixVectorNormBridge NLAResolventVectorAccuracy
open scoped Classical Matrix.Norms.L2Operator
structure FrozenMeasuredScores {p:Parameters} {r s:ℕ} (D:SourceData p.n r s) (score:Fin p.n→ℝ)
    (flags:Finset (Fin p.n)) (f:MachineState):Prop where
  count:f.indices 114013=flags.card
  allowed:f.indices 107700=paperM p.n p.depth
  threshold:f.registers 114001=4*M p
  observed:∀ i,i∈flags ↔ 4*M p<score i
  words:∀ i,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((score i^2:ℝ):ℂ)
  nonnegative:∀ i,0≤score i
  lower:∀ i,trueRatio D i/4≤score i
  unmarked:∀ i,i∉flags → trueRatio D i≤16*M p
  span:f.indices 114011+2*p.n≤f.indices 31
theorem freeze_measured_scores {p:Parameters} {r s width:ℕ} {D:SourceData p.n r s} {z:Fin p.n→ℂ}
    {pick:Selected D z} {a f:MachineState} {score:Fin p.n→ℝ} (data:TargetCountWords D z pick width a f score)
    (radius:a.registers 106180=p.radius) (allow:a.indices 107700=paperM p.n p.depth):
    FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset f:=by
  have nd:(markedLabels score (M p)).Nodup:=List.Nodup.filter _ (List.nodup_finRange p.n)
  have iff (i:Fin p.n):i∈(markedLabels score (M p)).toFinset ↔ 4*M p<score i:=by simp [markedLabels]
  refine ⟨?_,data.cap.trans allow,?_,iff,fun i=>(data.scores i).1,?_,fun i=>(data.scores i).2.1,?_,data.scoreLive.le⟩
  · rw [List.toFinset_card_of_nodup nd]
    simpa only [M,radius] using data.count
  · simpa only [M,radius] using data.threshold
  · intro i
    have gap:0<nearestGap D.μ i:=(nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index D.dimension i)).1
    have pos:0≤trueRatio D i:=div_nonneg (norm_nonneg _) gap.le
    linarith only [pos,(data.scores i).2.1]
  · intro i hi
    have s:=not_lt.mp (fun lt=>hi ((iff i).mpr lt))
    linarith only [s,(data.scores i).2.1]
end NLARootBatch.Gather
end
