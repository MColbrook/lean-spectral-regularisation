module

public import SpectralRegularisation.Implementation.RootBatchFastRealRightCofactorsWork
public import SpectralRegularisation.Implementation.RootBatchFastRealLeftCofactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAlgebra
  NLABalancedRecoveryStageSequence NLARootBatch.Gather NLAGeneralRectangularProductWords NLAFFTClientCauchyDenseCanonicalData
def fastQueryPair:=sequenceProgram (singleQuery true) (singleQuery false)
private theorem liftCall {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState} (h:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=
  ⟨h.order,h.right,h.left,h.lambda,h.q,h.f,h.sh,h.queries,h.words,h.target⟩
private theorem liftAdj {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {a:MachineState}
    (h:AbsoluteAdjugateSources D z pick a) (k:ℕ):AbsoluteAdjugateSources D z pick (relocateState k a):=⟨h.rightWidth,h.leftWidth,h.rawR,h.rawL,h.R,h.L⟩
theorem execute_fast_query_pair {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (src:CallSource D z a) (r0:a.indices 181210=r) (l0:a.indices 181211=l) (apart:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (pick:Selected D z),execute fastQueryPair t a=some f ∧ Halted fastQueryPair f ∧
      t≤NLAFFTClientResolventQueryCofactorProgram.clock true 32 n r l n (a.indices 113707)+
        NLAFFTClientResolventQueryCofactorProgram.clock false 32 n l r n (a.indices 113707)+33 ∧
      CallSource D z f ∧ AbsoluteAdjugateSources D z pick f ∧ a.indices 31≤f.indices 31 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,56600≤k → k≠113711 → k≠113712 → f.indices k=a.indices k) ∧
      ∀ k,41≤k → f.registers k=a.registers k:=by
  obtain ⟨v,b,rr,rc,right,hb,pr,B,rm,R,rightSpan,ub,oldB,ix,realB⟩:=execute_right_cofactors D z a pc src apart
  let c:={b with pc:=0}
  have C:CallSource D z c:=⟨B.order,B.right,B.left,B.lambda,B.q,B.f,B.sh,B.queries,B.words,B.target⟩
  obtain ⟨u,f,lr,lc,left,hf,pl,F,lm,L,leftSpan,uf,oldF,fx,realF⟩:=execute_left_cofactors D z c rfl C apart
  let pick:Selected D z:=⟨rr,rc,lr,lc,rm,lm⟩
  have oldR:f.indices 113711=b.indices 113711:=fx _ (by decide) (by decide)
  have fk(k:ℕ)(hi:56600≤k)(r:k≠113711)(l:k≠113712):f.indices k=a.indices k:=(fx k hi l).trans (ix k hi r)
  have W:AbsoluteAdjugateSources D z pick f:=by
    refine ⟨(fk _ (by decide) (by decide) (by decide)).trans r0,(fk _ (by decide) (by decide) (by decide)).trans l0,?_,leftSpan,?_,L⟩
    · rw [oldR];exact rightSpan.trans uf
    · intro k i;rw [oldR];apply Eq.trans _ (R k i);apply read_prefix _ _ _ _ _ oldF
      exact (left_end _ r n _ _ k.isLt i.isLt).trans (by simpa [Nat.mul_assoc] using rightSpan)
  have query:c.indices 113707=a.indices 113707:=ix _ (by decide) (by decide)
  rw [query] at pl
  exact ⟨_,_,pick,execute_sequence _ _ _ _ _ _ _ right hb left,halted_sequence _ _ _ hf,by omega,liftCall F _,liftAdj W _,ub.trans uf,
    fun x hx=>(oldF x (hx.trans_le ub)).trans (oldB x hx),fk,fun k hi=>(realF _ hi).trans (realB _ hi)⟩
end NLARootBatch.Pairing
end
