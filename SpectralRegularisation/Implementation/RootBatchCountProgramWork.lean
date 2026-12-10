module

public import SpectralRegularisation.Implementation.RootBatchCurrentScoresWork
public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationWork
public import SpectralRegularisation.Implementation.RootBatchMarkedListWork

@[expose] public section

/-! Actual first all-label score and flag count with the transfer-pairing
denominator. The returned count and strict comparison use the same
fresh matched eigenvalues and selected resolvent rows and columns. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAccuracy NLARootLocalStagePotential
  NLABalancedRecoveryStageSequence NLAIndividualReferenceSelectorFrontRoot NLAIndividualReferenceSelectorFrontData
  NLAIndividualReferenceSelectorFrontProgram NLAIndividualReferenceSelector

open scoped Matrix.Norms.L2Operator

def countProgram := sequenceProgram Normalize.normalizeProgram frontProgram

theorem count_current {n r s : ℕ} {D : SourceData n r s} {z : Fin n→ℂ} {pick : Selected D z}
    (p : Parameters) (a : MachineState) (pc : a.pc=0)
    (cur : Current D z pick a) (inj : Function.Injective z) (npar : p.n=n) (radius : a.registers 106180=p.radius) :
    ∃ (t u : ℕ) (norm f : MachineState),
      execute countProgram (t+1+u) a=some f ∧ Halted countProgram f ∧ t≤15*n+17 ∧ u≤200*(n+1)^2 ∧
      Normalize.Ready a norm ∧ Result {norm with pc:=0} f ∧
      f.indices 114013=(markedLabels (candidateRatio D z pick) (M p)).length ∧
      (∀ i : Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=
        ((candidateRatio D z pick i^2:ℝ):ℂ)) ∧
      (∀ x,x<a.indices 31→f.memory x=a.memory x) ∧
      f.registers 114001=4*M p ∧ f.indices 107700=a.indices 107700 := by
  have nz (j : ℕ) (hj : j<a.indices 0) : Normalize.inputDen a j≠0:=by
    let i : Fin n:=⟨j,cur.dim ▸ hj⟩
    exact (actual_den cur i).symm ▸ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (cur.pairNz i)))
  obtain ⟨t,b,eb,hb,tb,ready⟩:=Normalize.normalize_correct a pc
    (radius ▸ p.radius_positive.ne') (cur.dim ▸ cur.alphaLive) (cur.dim ▸ cur.pairLive) nz
  let v:={b with pc:=0}
  have F : v.indices 31=a.indices 31+2*n:=ready.frontier.trans (by rw [cur.dim])
  have vn : v.indices 0=n:=ready.dim.trans cur.dim
  have ht : v.registers 114001=4*M p:=by
    rw [show v.registers 114001=4194304*(a.indices 0:ℝ)/a.registers 106180 from ready.threshold,cur.dim,radius]
    unfold M;rw [npar];ring
  have spans : SourcesBefore v:=by
    refine ⟨?_,?_,?_⟩
    · change b.indices 114001+2*v.indices 0≤v.indices 31
      rw [ready.query,vn,F];have:=cur.queryLive;omega
    · change b.indices 114002+2*v.indices 0≤v.indices 31
      rw [ready.alphaTable,vn,F]
    · change b.indices 114003+2*v.indices 0≤v.indices 31
      rw [ready.betaTable,vn,F];have:=cur.betaLive;omega
  obtain ⟨u,c,ec,hc,_,ub,cache⟩:=program_correct v rfl (vn ▸ D.dimension) spans
  have qwords (i : Fin n) : NLAPolynomialDegree.readComplex v.memory (v.indices 114001) i.val=z i:=by
    change NLAPolynomialDegree.readComplex b.memory (b.indices 114001) i.val=_
    rw [ready.query,←cur.queries i]
    unfold NLAPolynomialDegree.readComplex
    congr 1 <;> apply ready.memory <;> apply Or.inl <;> have h:=cur.queryLive <;> have hj:=i.isLt <;> omega
  have al (i : Fin n) : v.memory (v.indices 114002+2*i.val)=
      ‖sourceRight D (z i) (pick.rc i)‖^2/
        ‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2:=by
    change b.memory (b.indices 114002+2*i.val)=_
    rw [ready.alphaTable,ready.values i.val (cur.dim ▸ i.isLt),actual_quotient cur i]
  have be (i : Fin n) : v.memory (v.indices 114003+2*i.val)=‖sourceLeft D (z i) (pick.lr i)‖^2:=by
    change b.memory (b.indices 114003+2*i.val)=_
    rw [ready.betaTable,ready.memory _ (Or.inl (by have h:=cur.betaLive;have hi:=i.isLt;omega))]
    exact congrArg Complex.re (cur.beta i)
  have eq (i : Fin n) := selector_score_eq_square D z pick v vn inj qwords al be i
  have nm : 0≤M p:=by unfold M;positivity [p.radius_positive]
  have cnt := marked_labels_count v (candidateRatio D z pick) (M p) vn
    (fun i=>score_strict_iff D z pick inj i (M p) nm v (eq i) ht)
  let f:=relocateState Normalize.normalizeProgram.length c
  have run:=execute_sequence Normalize.normalizeProgram frontProgram a b c t u eb hb ec
  refine ⟨t,u,b,f,run,halted_sequence _ _ _ hc,cur.dim ▸ tb,vn ▸ ub,ready,⟨{cache.cache with},cache.frontier⟩,
    cache.cache.bad_count.trans cnt,?_,?_,(cache.cache.reals 114001 (by decide)).trans ht,?_⟩
  · intro i
    change NLAPolynomialDegree.readComplex c.memory (c.indices 114011) i.val=_
    rw [cache.cache.score_public,cache.cache.score_words _ (vn ▸ i.isLt),eq i]
  · intro x hx
    exact (cache.cache.memory x (Or.inl (by rw [F];omega))).trans (ready.memory x (Or.inl hx))
  · exact (cache.cache.metadata 107700 (by unfold PublicIndex;decide)).trans (ready.indices _ (by decide) (by decide) (by decide))

end NLARootBatch
end
