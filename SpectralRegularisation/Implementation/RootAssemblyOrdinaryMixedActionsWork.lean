module

public import SpectralRegularisation.Implementation.RootAssemblyConfirmedMixedLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedPricedRestartWork
public import SpectralRegularisation.Implementation.RootAssemblyUniformOrdinarySeedWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryFrozenStopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference
  NLARootTerminalCompact NLARootLocalStagePotential NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootBatch.PricedIteration NLARootGlobalExponentBudget NLARootDepthZero
open scoped Matrix.Norms.L2Operator

def BatchAction (batch:Program) (p:Parameters) (A base:CMatrix p.n) (phase finalBill:ℝ):Prop:=
  ∀ j s,IndividualCheckpoint p A base j s → Layout p.n s → s.indices 114016=2 →
      ∃ t f,execute batch t (frame s 0)=some f ∧ Halted batch f ∧
       ((∃ k:ℕ,0<k ∧ ReadyReference p A base f ∧ stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f ∧
         (t:ℝ)+6≤2*(k:ℝ)*phase) ∨
        (∃ k:ℕ,FrozenPayload p A f ∧ f.indices 114016=3 ∧
         stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤stateEnergy p f ∧ (t:ℝ)+6≤finalBill+(k:ℝ)*phase))

def mixedOrdinary {q R:ℕ} (entry:Program) (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend) (batch:Program):=
  sequenceProgram entry (sequenceProgram restartCompact (confirmedMixedCode sch be batch))

theorem ordinary_mixed_from_actions (depth:ℕ) (mode:depth≤1) {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (entry:Program) (K:ℝ),0<K ∧ ∀ (batch:Program) (phase bill:Parameters→ℝ),
      (∀ p,0≤phase p ∧ 0≤bill p) →
      (∀ (p:Parameters) (A base:CMatrix p.n),p.depth=depth → accelerated p → BatchAction batch p A base (phase p) (bill p)) →
      ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (t:ℕ) (f:MachineState),
        let c:=mixedOrdinary entry sch be batch
        let B:=cast (congrArg CMatrix dim.symm) A
        let rate:=rateByGain (individualBill q R be C p) (phase p) p.n (paperM p.n p.depth)
        p.depth=depth ∧ p.delta=δ ∧ (p.L:ℝ)≤logBudget ((n:ℝ)/δ) ∧
        execute c t (initialState n A δ)=some f ∧ Halted c f ∧
        (t:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+rate*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill p+
          6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11 ∧
        ((ObservedRetained p B base f ∧ f.indices 114016=0) ∨
         (∃ (scores:Fin p.n→ℝ) (flags:Finset (Fin p.n)),FrozenStop c p B t f scores flags ∧ f.indices 114016=3)) := by
  obtain ⟨entry,K,hK,init⟩:=ordinary_accelerated_seed depth mode
  refine ⟨entry,K,hK,?_⟩;intro batch phase bill non actions n A δ big normal pos half
  obtain ⟨p,dim,base,v,a,dep,tol,first,hf,stored,controls,_,level,cost⟩:=init n A δ big normal pos half
  subst n;subst δ
  have ac:accelerated p:=⟨dep.trans_le mode,big⟩
  obtain ⟨u,b,go,hb,cp,lay,_,time⟩:=priced_restart_compact stored controls
  obtain ⟨w,g,ex,hg,res,spent⟩:=confirmed_mixed_from_batch_kernel sch hq be adopt batch ac (phase p) (bill p)
    (non p).1 (non p).2 (actions p A base dep ac) (s:=b) ⟨0,cp,lay⟩
  let mid:=relocateState restartCompact.length g
  let out:=relocateState entry.length mid
  let t:=v+1+(u+1+w)
  have e:execute (mixedOrdinary entry sch be batch) t (initialState p.n A p.delta)=some out:=
    execute_sequence _ _ _ _ _ _ _ first hf (execute_sequence _ _ _ _ _ _ _ go hb ex)
  have endH:Halted (mixedOrdinary entry sch be batch) out:=halted_sequence _ _ _ (halted_sequence _ _ _ hg)
  refine ⟨p,rfl,base,t,out,dep,rfl,level,e,endH,?_,?_⟩
  · have cap:(u:ℝ)≤3000400*((p.n:ℝ)+1)^2*(p.L:ℝ):=by exact_mod_cast time
    dsimp only [t];push_cast;linarith only [cap,spent,cost]
  · rcases res with ⟨j,y,s,r,f,obs,ctl,scan,sh,tag,same⟩|⟨fp,tag⟩
    · have read := congrArg (fun z:MachineState=>z.indices 114016) same
      have eq:out.indices 114016=f.indices 114016:=read
      exact Or.inl ⟨⟨j,y,s,r,f,obs,ctl,scan,sh,tag,same⟩,eq.trans tag⟩
    · have endFrozen:FrozenPayload p A out:=fp.pc _
      obtain ⟨scores,flags,ins,nonneg,threshold,count⟩:=endFrozen.words
      exact Or.inr ⟨scores,flags,⟨e,endH,ins,normal,ac,nonneg,threshold,endFrozen.tolerance,endFrozen.spans,count⟩,tag⟩
end NLARootBatch.MixedReference
end
