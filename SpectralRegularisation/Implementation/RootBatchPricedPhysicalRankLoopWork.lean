module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesAtControlWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankCommitWork
public import SpectralRegularisation.Implementation.RootBatchControlledIterationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
  NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter NLARootBatch.FinalQ
open scoped Matrix.Norms.L2Operator

open NLARootBatch.Log.Correction
open NLARootBatch.ActualTrial
open NLARootGeneralGenerator NLARootBatch.PricedIteration NLARootBatch.FactoredPerturbation NLARootBatch.Iterate NLARootBatch.ActualTrial NLARootTerminalCompact NLARootBatch.MixedReference
/-- The scan and sign bounds apply to runs on their consecutive physical states.
The loop tests the actual rank and strict count at each visited state. -/
theorem priced_measured_loop {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{initial:MachineState}
    (b:ObservedBatch p A base j initial)(score update:Program)(scoreTicks updateTicks digits:ℕ)
    (scan:∀(i:ℕ)(a:MachineState),b.Entry i a → a.pc=0 → i≤paperK p.n →
      ∃u v,execute score u a=some v ∧ Halted score v ∧ Nonempty (b.Scored i v) ∧ Nat.clog 2 (v.indices 31+1)≤digits ∧ u≤scoreTicks)
    (commit:∀(i:ℕ)(a:MachineState),b.Scored i a → Nat.clog 2 (a.indices 31+1)≤digits → i<paperK p.n → a.indices 107700<a.indices 114013 →
      ∃u v,execute update u {a with pc:=0}=some v ∧ Halted update v ∧ b.Entry (i+1) v ∧ u≤updateTicks)
    (s:MachineState)(entry:b.Entry 0 s)(pc:s.pc=0):
    let body:=sequenceProgram update score
    let prog:=sequenceProgram score (Iterate.code body)
    ∃i t f,i≤paperK p.n ∧ execute prog t s=some f ∧ Halted prog f ∧ Nonempty (b.Scored i f) ∧
     Nat.clog 2 (f.indices 31+1)≤digits ∧ (i=paperK p.n ∨ f.indices 114013≤f.indices 107700) ∧
     t≤scoreTicks+3+i*(scoreTicks+updateTicks+4):=by
  intro body prog
  let inv:ℕ→MachineState→Prop:=fun i a=>Nonempty (b.Scored i a) ∧ Nat.clog 2 (a.indices 31+1)≤digits
  let unit:=scoreTicks+updateTicks+4
  let credit:ℕ→ℕ:=fun i=>i*unit
  obtain ⟨u0,v0,start,h0,⟨r0⟩,bits0,clk0⟩:=scan _ _ entry pc (Nat.zero_le _)
  have advance:∀i a,i<paperK p.n → a.indices 130802=i → a.indices 107710=paperK p.n → a.indices 107700<a.indices 114013 →
       inv i a → ∃ t f,execute body t {a with pc:=0}=some f ∧ Halted body f ∧ credit i+(2+t+1)≤credit (i+1) ∧
         f.indices 130802=i+1 ∧ f.indices 107710=paperK p.n ∧ inv (i+1) f:=by
    rintro i a lt _ _ marked ⟨⟨r⟩,bits⟩
    obtain ⟨u,g,write,hw,en,cu⟩:=commit i a r bits lt marked
    obtain ⟨v,f,load,hf,⟨next⟩,bf,cv⟩:=scan _ _ (en.at_pc 0) rfl (by omega)
    have hs:=next.measured_headers
    refine ⟨u+1+v,relocateState update.length f,execute_sequence _ _ _ _ _ _ _ write hw load,halted_sequence _ _ _ hf,?_,hs.1,hs.2.1,⟨next.at_pc _⟩,bf⟩
    dsimp only [credit,unit];rw [Nat.add_mul,one_mul];omega
  have hd:=r0.measured_headers
  obtain ⟨i,t,last,_,hi,run,hf,_,_,guard,⟨⟨output⟩,bits⟩,clk⟩:=Iterate.loop_to_stop body (paperK p.n) credit inv advance
      (paperK p.n) 0 v0 (Nat.zero_add _) hd.1 hd.2.1 ⟨⟨r0⟩,bits0⟩
  let f:=relocateState score.length {last with pc:=Iterate.finish body}
  have fin:Nonempty (b.Scored i f):=⟨output.at_pc _⟩
  refine ⟨i,u0+1+t,f,hi,execute_sequence _ _ _ _ _ _ _ start h0 run,halted_sequence _ _ _ hf,fin,bits,guard,?_⟩
  dsimp only [credit,unit,Nat.zero_mul,Nat.zero_add] at clk
  omega
end NLARootBatch.Gather
end
