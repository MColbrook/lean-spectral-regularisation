module

public import SpectralRegularisation.Implementation.RootBatchPairTransposeSourceWork
public import SpectralRegularisation.Implementation.RootBatchDerivativePointOrderLiveWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAGeneralRectangularProductWords NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
structure OriginalCauchyArrays {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (a:MachineState):Prop where
  size:a.indices 187200=n
  rankR:a.indices 187201=r
  rankL:a.indices 187202=s
  poleSpan:a.indices 187170+2*n≤a.indices 31
  qSpan:a.indices 187171+2*(n*r)≤a.indices 31
  shSpan:a.indices 187172+2*(s*n)≤a.indices 31
  nodeSpan:a.indices 113707+2*n≤a.indices 31
  pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 187170) i.val=D.eigenvals i
  q:∀ (i:Fin n) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187171) (i.val*r+β.val)=D.Q i β
  sh:∀ (α:Fin s) (i:Fin n),NLAPolynomialDegree.readComplex a.memory (a.indices 187172) (α.val*n+i.val)=star (D.S i α)
  node:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i
def sourceTransposeRoute:List Assignment:=[.literal 3 0,.add 187180 187200 3,.add 187181 187201 3,.add 187182 187171 3]
def derivativeRoute:List Assignment:=[.literal 3 0,.add 0 187200 3,.add 1 187201 3,.add 2 187202 3,
  .add 15 187170 3,.add 16 187183 3,.add 17 187172 3,.add 18 113707 3,.add 19 187200 3]
def orientCauchySource:=sequenceProgram (program sourceTransposeRoute) (sequenceProgram transposeAtFront (program derivativeRoute))
theorem orient_cauchy_source {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} (a:MachineState) (pc:a.pc=0) (A:OriginalCauchyArrays D z a):
    ∃ t f,execute orientCauchySource t a=some f ∧ Halted orientCauchySource f ∧ t≤21*(n*r+r+1)+27 ∧
      DerivativeInputs D z f ∧ a.indices 31≤f.indices 31 ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,113200≤k → k∉[187180,187181,187182,187183] → f.indices k=a.indices k) ∧ ∀ k,1≤k → f.registers k=a.registers k:=by
  let c:={run sourceTransposeRoute a with pc:=0}
  obtain ⟨go1,h1,_⟩:=program_correct sourceTransposeRoute a pc
  have st:c.indices 187180=n ∧ c.indices 187181=r ∧ c.indices 187182=a.indices 187171:=by
    simp [c,sourceTransposeRoute,run,applyAssignment,destination,value,A.size,A.rankR]
  have cm:c.memory=a.memory:=run_memory _ _
  have cf:c.indices 31=a.indices 31:=by simp [c,sourceTransposeRoute,run,applyAssignment,destination,value]
  have ci (k:ℕ) (hk:113200≤k) (skip:k∉[187180,187181,187182,187183]):c.indices k=a.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    simp [c,sourceTransposeRoute,run,applyAssignment,destination,value,Function.update_of_ne skip.1,Function.update_of_ne skip.2.1,
      Function.update_of_ne skip.2.2.1,Function.update_of_ne (show k≠3 by omega)]
  obtain ⟨v,b,trans,hb,bt,ptr,top,qtr,keep,ix,rr⟩:=transpose_at_front n r (a.indices 187171) c rfl st.1 st.2.1 st.2.2 (cf.symm ▸ by simpa only [Nat.mul_assoc] using A.qSpan)
  let e:={b with pc:=0}
  obtain ⟨exit,he,_⟩:=program_correct derivativeRoute e rfl
  let f:=run derivativeRoute e
  have fm:f.memory=b.memory:=run_memory _ _
  have bi (k:ℕ) (hk:113200≤k) (skip:k∉[187180,187181,187182,187183]):e.indices k=a.indices k:=
    (ix k (by omega) (by intro eq;subst k;exact skip (by decide))).trans (ci k hk skip)
  have finalI (k:ℕ) (hk:113200≤k) (skip:k∉[187180,187181,187182,187183]):f.indices k=a.indices k:=by
    simpa [f,derivativeRoute,run,applyAssignment,destination,value,Function.update_of_ne (show k≠0 by omega),Function.update_of_ne (show k≠1 by omega),
      Function.update_of_ne (show k≠2 by omega),Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠15 by omega),
      Function.update_of_ne (show k≠16 by omega),Function.update_of_ne (show k≠17 by omega),Function.update_of_ne (show k≠18 by omega),
      Function.update_of_ne (show k≠19 by omega)] using bi k hk skip
  have dims:f.indices 0=n ∧ f.indices 1=r ∧ f.indices 2=s ∧ f.indices 19=n ∧ f.indices 15=a.indices 187170 ∧
      f.indices 16=c.indices 31+2*r ∧ f.indices 17=a.indices 187172 ∧ f.indices 18=a.indices 113707 ∧ f.indices 31=(c.indices 31+2*r)+2*n*r:=by
    simp [f,derivativeRoute,run,applyAssignment,destination,value,bi 187200 (by decide) (by decide),bi 187201 (by decide) (by decide),
      bi 187202 (by decide) (by decide),bi 187170 (by decide) (by decide),bi 187172 (by decide) (by decide),bi 113707 (by decide) (by decide),
      A.size,A.rankR,A.rankL,show e.indices 187183=_ from ptr,show e.indices 31=_ from top]
  obtain ⟨fn,fr,fs,fn',fl,fq,fsh,fz,ff⟩:=dims
  have grow:a.indices 31≤f.indices 31:=by rw [ff,cf];omega
  have orig (x:ℕ) (hx:x<a.indices 31):f.memory x=a.memory x:=(congrFun fm x).trans ((keep x (cf.symm ▸ hx)).trans (congrFun cm x))
  have inps:DerivativeInputs D z f:=by
    refine ⟨fn,fn',fs,fr,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · change f.indices 15+2*f.indices 0≤f.indices 31;rw [fl,fn];exact A.poleSpan.trans grow
    · change f.indices 16+2*f.indices 0*f.indices 1≤f.indices 31;rw [fq,fn,fr,ff]
    · change f.indices 17+2*f.indices 0*f.indices 2≤f.indices 31;rw [fsh,fn,fs];apply le_trans _ grow;simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using A.shSpan
    · change f.indices 18+2*f.indices 19≤f.indices 31;rw [fz,fn'];exact A.nodeSpan.trans grow
    · intro i;change NLAPolynomialDegree.readComplex f.memory (f.indices 18) i.val=_;rw [fz];apply Eq.trans _ (A.node i);apply read_prefix _ _ _ _ _ orig;have space:=A.nodeSpan;omega
    · intro i;change NLAPolynomialDegree.readComplex f.memory (f.indices 15) i.val=_;rw [fl];apply Eq.trans _ (A.pole i);apply read_prefix _ _ _ _ _ orig;have space:=A.poleSpan;omega
    · intro α i;change NLAPolynomialDegree.readComplex f.memory (f.indices 17) (f.indices 0*α.val+i.val)=_;rw [fsh,fn,Nat.mul_comm n α.val]
      apply Eq.trans _ (A.sh α i);apply read_prefix _ _ _ _ _ orig
      exact (left_end _ s n α.val i.val α.isLt i.isLt).trans (by simpa [Nat.mul_assoc] using A.shSpan)
    · intro β i;change NLAPolynomialDegree.readComplex f.memory (f.indices 16) (f.indices 0*β.val+i.val)=_;rw [fq,fn,fm]
      exact (qtr i.val i.isLt β.val β.isLt).trans ((congrArg (fun m=>NLAPolynomialDegree.readComplex m (a.indices 187171) (r*i.val+β.val)) cm).trans (by rw [Nat.mul_comm r i.val];exact A.q i β))
  have rt:=execute_sequence _ _ _ _ _ _ _ trans hb exit
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go1 h1 rt,halted_sequence _ _ _ (halted_sequence _ _ _ he),by change 4+1+(v+1+9)≤_;omega,
    ⟨inps.dim,inps.queries,inps.leftRank,inps.rightRank,⟨inps.live.poles,inps.live.right,inps.live.left,inps.live.query⟩,inps.query,inps.pole,inps.left,inps.right⟩,grow,orig,finalI,?_⟩
  intro k hk;exact (congrFun (run_reals derivativeRoute e) k).trans ((rr k hk).trans (congrFun (run_reals sourceTransposeRoute a) k))
end NLARootBatch.Pairing
end
