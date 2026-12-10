module

public import SpectralRegularisation.Implementation.RootAssemblyMixedFinalScanWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedFrozenFeasibilityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference
  NLARootTerminalCompact NLARootLocalStagePotential NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

def confirmedMixedCode {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend) (batch:Program) :=
  sequenceProgram (code (branchProgram batch (individualAction sch be))) finishMixed

theorem confirmed_mixed_from_batch_kernel {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C) (batch:Program) {p:Parameters}
    {A base:CMatrix p.n} (acc:accelerated p) (phase finalBill:ℝ) (hp:0≤phase) (hb:0≤finalBill)
    (step:∀ j s,IndividualCheckpoint p A base j s → Layout p.n s → s.indices 114016=2 →
      ∃ t f,execute batch t (frame s 0)=some f ∧ Halted batch f ∧
       ((∃ k:ℕ,0<k ∧ ReadyReference p A base f ∧ stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f ∧
         (t:ℝ)+6≤2*(k:ℝ)*phase) ∨
        (∃ k:ℕ,FrozenPayload p A f ∧ f.indices 114016=3 ∧
         stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤stateEnergy p f ∧ (t:ℝ)+6≤finalBill+(k:ℝ)*phase)))
    {s:MachineState} (start:ReadyReference p A base s):
    let r:=rateByGain (individualBill q R be C p) phase p.n (paperM p.n p.depth)
    ∃ t f,execute (confirmedMixedCode sch be batch) t {s with pc:=0}=some f ∧ Halted (confirmedMixedCode sch be batch) f ∧
      (ObservedRetained p A base f ∨ (FrozenPayload p A f ∧ f.indices 114016=3)) ∧
      (t:ℝ)≤r*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+finalBill+3000000*((p.n:ℝ)+1)^2*(p.L:ℝ)+9 := by
  intro rate
  have mlow:=paperM_accelerated_lower p acc
  have mpos:0<paperM p.n p.depth:=by omega
  have mReal:(32768:ℝ)≤paperM p.n p.depth:=by exact_mod_cast mlow
  obtain ⟨v,out,run,halt,endState,clock⟩:=mixed_loop_of_priced_batches sch hq be adopt batch acc (FrozenPayload p A)
    (fun f payload off pc=>payload.scratch off pc) phase finalBill hb (by
      intro r j a cp layout flag
      obtain ⟨t,f,ex,hf,case⟩:=step j a cp layout flag
      refine ⟨t,f,ex,hf,?_⟩
      rcases case with ⟨k,kpos,ready,gain,spent⟩|⟨k,frozen,tag,gain,spent⟩
      · have kr:(1:ℝ)≤k:=by exact_mod_cast kpos
        have mass:=mul_le_mul kr mReal (by norm_num) (by positivity)
        refine Or.inl ⟨ready,by linarith only [gain,mass],?_⟩
        apply complete_batch_paid_by_gain (k:=k) mpos hp spent
        linarith only [gain]
      · have feasible:=frozen.feasible cp.stored.seed.input_bound
        refine Or.inr ⟨frozen,tag,feasible.1,feasible.2,?_⟩
        apply early_batch_paid_by_gain (q:=k) mpos hp spent
        linarith only [gain]) start
  let c:MachineState:={out with pc:=0}
  have has:mixedExit p A base (FrozenPayload p A) c:=by
    rcases endState with ⟨⟨j,cp,l⟩,flag⟩|⟨frozen,tag⟩
    · refine Or.inl ⟨⟨j,?_,⟨l.dimension,l.proxy,l.right,l.inverse,l.nodes,l.current,l.front⟩⟩,flag⟩
      simpa only [c,Function.update_eq_self] using checkpoint_registers cp 0 (out.indices 6)
    · exact Or.inr ⟨frozen.pc 0,tag⟩
  obtain ⟨u,g,go,hh,bill,result⟩:=finish_mixed_reference c rfl has
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ run halt go,halted_sequence _ _ _ hh,?_,?_⟩
  · rcases result with ⟨j,w,b,r,f,obs,ctl,e,h,z,eq⟩|⟨frozen,tag⟩
    · exact Or.inl ⟨j,w,b,r,f,obs,ctl,e,h,z,eq⟩
    · exact Or.inr ⟨frozen.pc _,tag⟩
  · have cap:(u:ℝ)≤3000000*((p.n:ℝ)+1)^2*(p.L:ℝ)+4:=by exact_mod_cast bill
    change ((v+1+u:ℕ):ℝ)≤_
    push_cast;linarith only [clock,cap]
end NLARootBatch.MixedReference
end
