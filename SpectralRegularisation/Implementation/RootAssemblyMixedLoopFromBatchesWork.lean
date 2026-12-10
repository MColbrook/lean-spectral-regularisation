module

public import SpectralRegularisation.Implementation.RootAssemblyMixedActualIndividualWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedReferenceSpectralPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference
  NLARootTerminalCompact NLARootLocalStagePotential NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

def ReadyReference (p:Parameters) (A base:CMatrix p.n) (s:MachineState):Prop:=
  ∃ j,IndividualCheckpoint p A base j s ∧ Layout p.n s
def pointAt (p:Parameters) (s:MachineState):Point p.n:=⟨physicalB p.n s,physicalE p.n s⟩
def mixedExit (p:Parameters) (A base:CMatrix p.n) (frozen:MachineState→Prop) (s:MachineState):Prop:=
  (ReadyReference p A base s ∧ s.indices 114016=0) ∨ (frozen s ∧ s.indices 114016=3)
theorem checkpoint_tag {p:Parameters} {A base:CMatrix p.n} {s:MachineState} {j:ℕ} (cp:IndividualCheckpoint p A base j s):
    s.indices 114016≤2 := by
  obtain ⟨b,r,f,obs,flag,_⟩:=cp.prediction
  rw [flag,obs.result.decision]
  split <;> first | decide | split <;> decide

theorem ready_relocate {p:Parameters} {A base:CMatrix p.n} {s:MachineState} (h:ReadyReference p A base s) (offset:ℕ):
    ReadyReference p A base (relocateState offset s):=by
  obtain ⟨j,cp,lay⟩:=h
  refine ⟨j,?_,⟨lay.dimension,lay.proxy,lay.right,lay.inverse,lay.nodes,lay.current,lay.front⟩⟩
  simpa [relocateState,Function.update_eq_self] using checkpoint_registers cp (offset+s.pc) (s.indices 6)

theorem mixed_loop_of_priced_batches {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C) (batch:Program) {p:Parameters}
    {A base:CMatrix p.n} (acc:accelerated p) (frozen:MachineState→Prop)
    (stable:∀ f,frozen f → ∀ off pc, frozen (frame (relocateState off f) pc))
    (phase finalBill:ℝ) (hb:0≤finalBill)
    (advance:
      let r:=rateByGain (individualBill q R be C p) phase p.n (paperM p.n p.depth)
      ∀ j s,IndividualCheckpoint p A base j s → Layout p.n s → s.indices 114016=2 →
      ∃ t f,execute batch t (frame s 0)=some f ∧ Halted batch f ∧
        ((ReadyReference p A base f ∧ stateEnergy p s+1≤stateEnergy p f ∧
          (t:ℝ)+6≤r*(stateEnergy p f-stateEnergy p s)) ∨
        (frozen f ∧ f.indices 114016=3 ∧ (physicalB p.n f).charpoly.discr≠0 ∧ ‖physicalB p.n f‖≤2 ∧
          (t:ℝ)+6≤finalBill+r*(stateEnergy p f-stateEnergy p s+2))))
    {s:MachineState} (start:ReadyReference p A base s):
    let body:=branchProgram batch (individualAction sch be)
    let r:=rateByGain (individualBill q R be C p) phase p.n (paperM p.n p.depth)
    ∃ t f,execute (code body) t {s with pc:=0}=some f ∧ Halted (code body) f ∧ mixedExit p A base frozen f ∧
      (t:ℝ)≤r*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+finalBill+4 := by
  intro body rate
  obtain ⟨j₀,cp₀,l₀⟩:=start
  have npos:0<p.n:=by have :=p.order;omega
  have hn:(100:ℝ)≤p.n:=by exact_mod_cast (show 100≤p.n by have :=acc.2;omega)
  have coeff:0 ≤ individualBill q R be C p:=by
    unfold individualBill
    have :=compacted_body_coefficient_positive q R be C
    positivity
  have non:0≤rate:=by
    have a:0≤100*individualBill q R be C p/(p.n:ℝ):=div_nonneg (mul_nonneg (by norm_num) coeff) (Nat.cast_nonneg _)
    exact a.trans (le_max_left _ _)
  apply spectral_priced_outer p base body (ReadyReference p A base) (mixedExit p A base frozen) (pointAt p)
    rate finalBill non hb cp₀.stored.seed.discriminant ?_ ?_ ?_ s ⟨j₀,cp₀,l₀⟩ ?_
  · intro a ha;obtain ⟨j,c,layout⟩:=ha
    exact ⟨NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n a).charpoly_monic c.stored.ledger.simple,c.stored.ledger.norm⟩
  · intro a ha flag;obtain ⟨j,cp,l⟩:=ha
    obtain ⟨c,l'⟩:=frame_individual_checkpoint cp l (finish body)
    have bound:=checkpoint_tag cp
    exact Or.inl ⟨⟨j,c,l'⟩,by change a.indices 114016=0;omega⟩
  · intro a ha which;obtain ⟨j,cp,l⟩:=ha
    rcases which with one|two
    · obtain ⟨t,f,ex,hf,c,l',gain,time⟩:=charged_individual_branch sch hq be adopt batch acc cp l one
      refine ⟨t,f,ex,hf,Or.inl ⟨⟨j+1,c,l'⟩,?_,?_⟩⟩
      · change stateEnergy p a+1≤stateEnergy p f;linarith only [gain,hn]
      · exact individual_paid_by_gain npos coeff time (by change (p.n:ℝ)/100≤stateEnergy p f-stateEnergy p a;linarith only [gain])
    · obtain ⟨t,f,ex,hf,res⟩:=advance j a cp l two
      obtain ⟨go,stop⟩:=apply_true_batch batch (individualAction sch be) a f t two ex hf
      refine ⟨1+t,_,go,stop,?_⟩
      rcases res with ⟨next,gain,time⟩|⟨ended,mark,gap,norm,time⟩
      · refine Or.inl ⟨ready_relocate next 1,gain,?_⟩
        change ((1+t:ℕ):ℝ)+5≤rate*(stateEnergy p f-stateEnergy p a)
        push_cast;linarith only [time]
      · refine Or.inr ⟨Or.inr (by change 3≤f.indices 114016;omega),Or.inr ⟨stable f ended 1 (finish body),mark⟩,gap,norm,?_⟩
        change ((1+t:ℕ):ℝ)+5≤finalBill+rate*(stateEnergy p f-stateEnergy p a+2)
        push_cast;linarith only [time]
  · have h:=cp₀.stored.ledger.gain
    change Real.log ‖base.charpoly.discr‖-2≤stateEnergy p s
    change Real.log ‖base.charpoly.discr‖+(j₀:ℝ)≤stateEnergy p s at h
    linarith only [h,Nat.cast_nonneg (α:=ℝ) j₀]
end NLARootBatch.MixedReference
end
