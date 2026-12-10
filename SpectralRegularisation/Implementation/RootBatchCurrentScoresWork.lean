module

public import SpectralRegularisation.Implementation.RootBatchExactScoreWork
public import SpectralRegularisation.Implementation.RootBatchFirstScoreWordsWork
public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationLoopWork

@[expose] public section

/-! The real quotient instruction divides the selected right squared norm
by the squared norm of the same selected complex transfer pairing. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy
open scoped Matrix.Norms.L2Operator

structure Current {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (a : MachineState) : Prop where
  dim : a.indices 0=n
  queryLive : a.indices 113707+2*n≤a.indices 31
  alphaLive : a.indices 15+2*n≤a.indices 31
  betaLive : a.indices 16+2*n≤a.indices 31
  pairLive : a.indices 17+2*n≤a.indices 31
  queries : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i
  alpha : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 15) i.val=
    ((‖sourceRight D (z i) (pick.rc i)‖^2:ℝ):ℂ)
  beta : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 16) i.val=
    ((‖sourceLeft D (z i) (pick.lr i)‖^2:ℝ):ℂ)
  pair : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 17) i.val=
    sourcePairing D (z i) (pick.rc i) (pick.lr i)
  pairNz : ∀ i,sourcePairing D (z i) (pick.rc i) (pick.lr i)≠0

theorem actual_den {n r s : ℕ} {D : SourceData n r s} {z : Fin n→ℂ} {pick : Selected D z}
    {a : MachineState} (cur : Current D z pick a) (i : Fin n) :
    Normalize.inputDen a i.val=‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2 := by
  rw [Complex.sq_norm,←cur.pair i];rfl

theorem actual_quotient {n r s : ℕ} {D : SourceData n r s} {z : Fin n→ℂ} {pick : Selected D z}
    {a : MachineState} (cur : Current D z pick a) (i : Fin n) :
    Normalize.quotient a i.val=‖sourceRight D (z i) (pick.rc i)‖^2/‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2 := by
  unfold Normalize.quotient
  rw [actual_den cur i]
  exact congrArg (fun v:ℝ=>v/‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2) (congrArg Complex.re (cur.alpha i))

theorem current_data {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (D : SourceData n 1 1) (roots vectors a : MachineState) (span : NLARootLiteralInitialRoots.Spans n roots)
    (pre : ∀ i,i<roots.indices 31→a.memory i=roots.memory i)
    (dim : a.indices 0=n) (query : a.indices 113707=roots.indices 96081)
    (stat : NLALocalIterationCandidateStatisticsData.Result {vectors with pc:=0} a)
    (raw : NLALocalIterationCandidateData.Result sch n 1 1 (roots.indices 15) (roots.indices 17) (roots.indices 16)
      (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20) (roots.indices 31)
      {NLARootInitialCandidateMarshal.published {roots with pc:=0} with pc:=0} vectors)
    (data : ∀ i : Fin n,
      NLAPolynomialDegree.readComplex a.memory (a.indices 15) i.val=((‖sourceRight D (rootQuery n roots i) 0‖^2:ℝ):ℂ) ∧
      NLAPolynomialDegree.readComplex a.memory (a.indices 16) i.val=((‖sourceLeft D (rootQuery n roots i) 0‖^2:ℝ):ℂ) ∧
      NLAPolynomialDegree.readComplex a.memory (a.indices 17) i.val=sourcePairing D (rootQuery n roots i) 0 0 ∧
      sourcePairing D (rootQuery n roots i) 0 0≠0) :
    Current D (rootQuery n roots) (rankOnePick D _) a := by
  have qspan:=span.2.2.2.2.2.2
  have vd:=raw.dimension
  have grow : roots.indices 31≤vectors.indices 31:=by rw [raw.frontier];apply NLALocalIterationCandidateGeometry.source_le_live
  have v0 : ({vectors with pc:=0}:MachineState).indices 0=n:=vd
  have v31 : ({vectors with pc:=0}:MachineState).indices 31=vectors.indices 31:=rfl
  obtain ⟨aa,bb,pp⟩ : a.indices 15+2*n≤a.indices 31 ∧ a.indices 16+2*n≤a.indices 31 ∧ a.indices 17+2*n≤a.indices 31:=by
    rw [stat.alpha_pointer,stat.beta_pointer,stat.pairing_pointer,stat.frontier,v0,v31]
    unfold NLALocalIterationCandidateStatisticsData.finalEnd NLALocalIterationCandidateStatisticsData.pairingBase
      NLALocalIterationCandidateStatisticsData.betaBase
    omega
  refine ⟨dim,?_,aa,bb,pp,?_,fun i=>(data i).1,fun i=>(data i).2.1,fun i=>(data i).2.2.1,fun i=>(data i).2.2.2⟩
  · rw [query,stat.frontier,v0,v31]
    unfold NLALocalIterationCandidateStatisticsData.finalEnd NLALocalIterationCandidateStatisticsData.pairingBase
      NLALocalIterationCandidateStatisticsData.betaBase NLALocalIterationCandidateStatisticsData.alphaBase
      NLALocalIterationCandidateStatisticsData.transposeBase
    omega
  · intro i
    rw [query]
    unfold rootQuery NLAPolynomialDegree.readComplex
    congr 1 <;> apply pre <;> have hh:=i.isLt <;> omega

end NLARootBatch
end
