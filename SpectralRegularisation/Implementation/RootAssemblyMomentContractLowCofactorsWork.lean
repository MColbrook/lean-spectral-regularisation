module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentOrientAllCofactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularProductWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.Gather NLARootBatch.FactoredPerturbation NLAFFTClientCauchyDenseCanonicalData
def lowProductArgs (side:Bool):List Assignment:=[.literal 187419 0,.add 184200 132853 187419,.add 184201 180000 187419,
  .add 184202 (rowWidthPort side) 187419,.add 184203 132780 187419,.add 184204 187416 187419]
def contractLowCofactors (side:Bool):=sequenceProgram (orientTargets side) (sequenceProgram (program (lowProductArgs side)) freshProduct)

theorem contract_low_cofactors {n r l k:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z)
    (side:Bool) (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=n) (rank:s.indices 132853=k)
    (size:k≤numeratorWidth side r l) (live:s.indices 132780+2*k*numeratorWidth side r l≤s.indices 31)
    (sources:AbsoluteAdjugateSources D z pick s):
    let w:=numeratorWidth side r l
    let H:=rawMatrix s.memory (s.indices 132780) k w
    ∃ t f,execute (contractLowCofactors side) t s=some f ∧ Halted (contractLowCofactors side) f ∧
      t≤200*(n+1)*(w+1)^2+60 ∧ s.indices 31≤f.indices 184205 ∧ f.indices 184205+2*k*n=f.indices 31 ∧
      rawMatrix f.memory (f.indices 184205) k n=H*originalCofactorMatrix side D z pick ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i<186128 → f.indices i=s.indices i) ∧
      f.indices 186215=s.indices 186215:=by
  intro w H
  obtain ⟨u,a,orient,ha,time,cs,grow,table,old,hi,Hptr,rk,_⟩:=orient_actual_cofactors D z pick side s pc dim sources
  have dimA:a.indices 180000=n:=(execute_keeps_index _ _ _ _ _ (by cases side <;>unfold programKeepsIndex <;>decide +kernel) orient).trans dim
  have wide:a.indices (rowWidthPort side)=w:=by
    have hold:a.indices (rowWidthPort side)=s.indices (rowWidthPort side):=execute_keeps_index _ _ _ _ _
      (by cases side <;> unfold programKeepsIndex <;> decide +kernel) orient
    rw [hold];cases side <;>first | exact sources.leftWidth | exact sources.rightWidth
  obtain ⟨route,hc,_⟩:=program_correct (lowProductArgs side) {a with pc:=0} rfl
  let c:MachineState:={run (lowProductArgs side) {a with pc:=0} with pc:=0}
  have cfg:c.indices 184200=k ∧ c.indices 184201=n ∧ c.indices 184202=w ∧
      c.indices 184203=s.indices 132780 ∧ c.indices 184204=a.indices 187416 ∧ c.indices 31=a.indices 31:=by
    cases side <;> simp [c,run,lowProductArgs,rowWidthPort,applyAssignment,destination,value,rk,rank,dimA,Hptr] at wide ⊢ <;> exact wide
  obtain ⟨K,N,W,X,Y,T⟩:=cfg
  have cm:c.memory=a.memory:=run_memory (lowProductArgs side) _
  obtain ⟨v,g,prod,hg,clock,output,top,actual,prefixMem,regs⟩:=fresh_product c rfl
    (by rw [K,W,X,T];exact live.trans grow) (by rw [Y,W,N,T]; simpa only [Nat.mul_assoc] using cs)
  simp only [K,N,W,X,Y,T] at clock output top
  rw [K,W,N,X,Y,T,cm] at actual
  have ref:rawMatrix a.memory (s.indices 132780) k w=H:=by
    ext i j
    have span:=Nat.mul_le_mul_right w i.isLt;rw [Nat.succ_mul] at span
    have dx:=j.isLt
    apply gram_word_frame old
    change s.indices 132780+2*(i.val*w+j.val)+1<s.indices 31
    change s.indices 132780+2*k*w≤s.indices 31 at live
    rw [Nat.mul_assoc] at live;omega
  rw [ref,table] at actual
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ orient ha (execute_sequence _ _ _ _ _ _ _ route hc prod),
    halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,?_,?_,?_,?_,?_,?_⟩
  · change u+1+(6+1+v)≤200*(n+1)*(w+1)^2+60
    change u≤80*(n+1)*(w+1)+30 at time
    have cost:=NLAGeneralRectangularProductProgram.clock_schoolbook k n w
    have s0:k+1≤w+1:=Nat.succ_le_succ size
    have upper:=Nat.mul_le_mul_right (w+1) (Nat.mul_le_mul_right (n+1) s0)
    nlinarith
  · change s.indices 31≤g.indices 184205;rw [output];exact grow
  · change g.indices 184205+2*k*n=g.indices 31;rw [output,top]
  · change rawMatrix g.memory (g.indices 184205) k n=_;rw [output];exact actual
  · intro x hx;exact (prefixMem x (by rw [T];exact hx.trans_le grow)).trans ((congrFun cm x).trans (old x hx))
  all_goals
    first | intro i h1 h2 | skip
    apply (regs _ (by omega) (by omega) (by omega)).trans
    apply Eq.trans _ (hi _ (by omega) (by omega) (by omega))
    dsimp only [c]
    change (run (lowProductArgs side) {a with pc:=0}).indices _=({a with pc:=0}:MachineState).indices _
    apply run_index_outside;intro q hq eq
    have destAll:∀ q∈lowProductArgs side,destination q < 186000 ∨ destination q=187419:=by cases side <;> decide
    have :=destAll q hq;omega
end NLARootBatch.MomentConstruction
end
