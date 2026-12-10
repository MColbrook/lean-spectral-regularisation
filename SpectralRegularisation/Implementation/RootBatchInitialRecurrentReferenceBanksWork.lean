module

public import SpectralRegularisation.Implementation.RootBatchLoggedReferenceAtGramOutputWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramOriginalPoleAddressWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryLogAndIntegerGramsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalLoggedRescanWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithHeadReadoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
open NLARootRecurrentSelector NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry NLARootBatch.ExactHead
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootMixedQR
  NLARootBatch.GroupDriver NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator InnerProduct
/-- The actual stopped ordinary checkpoint is the only data-dependent entry premise. -/
theorem initial_recurrent_reference_banks {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃(t v u G:ℕ)(a ready raw f:MachineState)(D:SourceData p.n 1 1)(Q R U V:CMatrix p.n),
      let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
      let levels:=orderedLevel lv
      let τ:=spatialCutoff p.n
      let d:=highCount levels τ
      let prec:=momentPrecision τ p.n
      let x:=fun side i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i)
      execute (originalLogAndGrams sch) (t+1+v+1+u) {s with pc:=0}=some (relocateState (rescanCurrentLog sch).length f) ∧
      Halted (originalLogAndGrams sch) (relocateState (rescanCurrentLog sch).length f) ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+134 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L 1+sideCost p.n p.L 1+
        observedGramClock p.n (groupCount levels) d τ+21+integerBankClock p.n d prec ∧
      RoundObservation p A base j a ready raw ∧ raw.indices 114016=2 ∧
      LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) a ∧
      LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) f ∧
      a.indices 31=recordBase p.n G (s.indices 107710+1) ∧ a.indices 31≤f.indices 31 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧ D.H=H p ∧
      D.B=logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G f.memory ∧
      (∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ 8*G0 p≤‖D.B.charpoly.discr‖ ∧
      QRPrefix le_rfl (x false) (fun i=>2^levels i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^levels i) U V ∧
      (∀ side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (f.indices (mantissaPort side)) f) ∧
      ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      NumeratorInputs D G f ∧ (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(levels i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n :=by
  obtain ⟨t,v,G,a,ready,raw,b,D,go,hb,restart,time,scanCost,scan,hr,obs,ctrl,flag2,book,num,words,cap,dx,dw,dp,dh,mat,floors,dist,_,disc,_,_,_⟩:=
    flag_two_logged_rescan sch hq cp flag
  obtain ⟨u,f,Q,R,U,V,run,hf,cost,qr,ul,bank,_,_,_,_,_,_,_,cut,spent,ok,head,_,numer,_,growth,mem⟩:=
    integer_grams_with_exact_head_source obs ctrl scan hr flag2 D dx dw dp num words
  have run':execute referenceIntegerGrams u {b with pc:=0}=some f:=restart ▸ run
  have fm:=log_matrix_before (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) book.logLive mem
  have frame(i:ℕ)(hi:i∈oldLogPorts):f.indices i=a.indices i:=
    (integer_stage_log_ports (a:={raw with pc:=0}) (f:=f) run i hi).trans (second_scan_log_ports (a:={a with pc:=0}) (f:=raw) scan i hi)
  have keep:f.indices 120004=a.indices 120004:=(integer_stage_nodes_pointer (a:={raw with pc:=0}) (f:=f) run).trans (scan_nodes_pointer (a:={a with pc:=0}) (f:=raw) scan)
  have inputHead:=head
  rw [dx,dw,dp] at inputHead
  have preserved:=log_and_cached_source book inputHead growth mem frame keep
  exact ⟨t,v,u,G,a,ready,raw,f,D,Q,R,U,V,execute_sequence _ _ _ _ _ _ _ go hb run',halted_sequence _ _ _ hf,
    time,scanCost,cost,obs,flag2,book,preserved,cap,growth,dx,dw,dp,dh,mat.trans fm.symm,floors,dist,disc,qr,ul,bank,head,numer,mem,cut,spent,ok⟩
end NLARootBatch.Log.Pack
end
