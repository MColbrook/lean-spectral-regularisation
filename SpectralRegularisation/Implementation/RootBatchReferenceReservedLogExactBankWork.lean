module

public import SpectralRegularisation.Implementation.RootBatchReservedLogWithControlsWork
public import SpectralRegularisation.Implementation.RootBatchReserveControlsWork
public import SpectralRegularisation.Implementation.RootAssemblyActualReservedLogWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLARootBatch.ReferenceTransport NLARootLocalStagePotential NLARootIndividualReference
  NLARootBatch.Log NLARootBatch.Log.Pack NLAIndividualMatrixVector NLARootOldPoleInitialRuntime NLARootOldPoleOneColumn NLARootOldPoleFrobenius

theorem current_reserved_log_with_base {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready selected:MachineState}
    (stored:StoredRound p A base j s) (ctl:RoundControls p s) (pc:s.pc=0)
    (obs:RoundObservation p A base j s ready selected) (flag:selected.indices 114016=2):
    ∃ (t G:ℕ) (f:MachineState) (D:SourceData p.n 1 1),execute (currentReservedLog sch) t s=some f ∧ Halted (currentReservedLog sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(p.n+1)^2+36*p.n+127 ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q R p.n (s.indices 31) ∧ RoundControls p f ∧ s.indices 31≤G ∧ (∀x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ k,k∈[91010,118000,120001,120002,120003,120004] → f.indices k=s.indices k) ∧ NumeratorInputs D G f ∧ f.indices 131202=G ∧ f.indices 130800=p.n ∧ f.indices 130801=recordBase p.n G 1 ∧ f.indices 130802=0 ∧ f.indices 107710=s.indices 107710 ∧
      f.indices 31=recordBase p.n G (f.indices 107710+1) ∧
      (∀ i,i<f.indices 107710 → recordBase p.n (recordBase p.n G 1) i+6*p.n+2≤f.indices 31) ∧
      D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧ D.eigenvals=physicalValues p.n s ∧ D.H=H p ∧
      D.B=D.X₀*(diagonal D.eigenvals+coord (storedTerm p.n G f.memory))*D.W₀ ∧
      (∀ i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧ 8*G0 p≤‖D.B.charpoly.discr‖:=by
  obtain ⟨u,a,runA,ha,res,time⟩:=execute_starter_on_current sch hq stored ctl pc
  obtain ⟨D,B,X,W,P,qv,sv,coreW,Hh,_,_,move,keep,floor,span⟩:=actual_current_source obs flag ctl res
  obtain ⟨bp,xp,wp,_,nr,routeTop,lev,regA,mA,_⟩:=starter_routing s
  have dim:(starterInput s).indices 0=p.n:=nr.trans obs.dimension
  obtain ⟨flat,_,_,_,_,mat,_,_⟩:=starter_readbacks res dim
  rw [mA,bp,xp,wp,lev,regA,ctl.level,ctl.delta,ctl.radius] at mat
  rw [NLARootInstalledArrayViews.matrix_words s (s.indices 120001) p.n,
    NLARootInstalledArrayViews.matrix_words s (s.indices 120002) p.n,
    NLARootInstalledArrayViews.matrix_words s (s.indices 120003) p.n] at mat
  have evals(i:Fin p.n):((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖:=by
    rw [P,B,mat];exact observed_initial_evaluations obs flag i
  let a0:MachineState:={a with pc:=0}
  obtain ⟨b,ex,hb,num,mem,reg,ix⟩:=save_current_flat_numerators D a0 rfl qv sv span
  let b0:MachineState:={b with pc:=0}
  have old:b0.indices 31=a.indices 31:=ix _ (by decide)
  have port:b0.indices 17=a.indices 17:=ix _ (by decide)
  have real(i:Fin p.n):star (readVector p.n b0.memory (b0.indices 17) i)=readVector p.n b0.memory (b0.indices 17) i:=by
    change star (readVector p.n b.memory (b0.indices 17) i)=readVector p.n b.memory (b0.indices 17) i
    rw [port,mem,flat];simp
  obtain ⟨v,g,eg,hg,price,bank,nd,pending,ct,limit,front,room,low,raw,head⟩:=reserve_real_starter D b0 rfl
    ((ix 0 (by decide)).trans (res.dimension.trans dim)) (by rw [port,old];exact span)
    (by change D.Q=column (readVector p.n b.memory (b0.indices 17));rw [port,mem];exact qv)
    (by change D.S=column (readVector p.n b.memory (b0.indices 17));rw [port,mem];exact sv)
    (by change D.F=core (b.registers 106165);rw [reg];exact coreW) real (by exact {num with}) old.ge
  rw [old] at bank pending head front room
  rw [←limit] at front room
  have joined:=execute_sequence _ _ _ _ _ _ _ ex hb eg
  let f:=relocateState (startAtReference sch).length (relocateState (program saveStarterNumerators).length g)
  have sameCap:g.indices 107710=s.indices 107710:=limit.trans ((ix _ (by decide)).trans ((res.high_indices _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((starter_routing s).2.2.2.2.2.2.2.2.2 _ (by decide))))
  have data:NumeratorInputs D (a.indices 31) f:=by exact {raw with}
  have sf:(starterInput s).indices 31=s.indices 31:=(starter_routing s).2.2.2.2.2.1
  have growing:s.indices 31≤a.indices 31:=by rw [res.frontier,sf];unfold arenaEnd;omega
  have memBehind(x:ℕ)(hx:x<s.indices 31):f.memory x=s.memory x:=by
    have aeq:=res.memory x (Or.inl (sf ▸ hx))
    exact ((low x (by rw [old];exact hx.trans_le growing)).trans (congrFun mem x)).trans (aeq.trans (congrFun mA x))
  have hold(z:ℕ)(hz:z∈[91010,118000,120001,120002,120003,120004]):f.indices z=s.indices z:=by
    have init:(starterInput s).indices z=s.indices z:=(starter_routing s).2.2.2.2.2.2.2.2.2 _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢;omega)
    have az:a.indices z=(starterInput s).indices z:=by apply res.high_indices <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz <;> omega
    have bz:b.indices z=a.indices z:=ix _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢;omega)
    have keepz:programKeepsIndex seedAndRoom z:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
    have gz:=execute_keeps_index seedAndRoom z _ _ _ keepz eg
    exact gz.trans (bz.trans (az.trans init))
  have baseC:RoundControls p b:=(saved_source_frame res ctl mem reg ix).2.2.2.2
  have cb:RoundControls p b0:=⟨baseC.level,baseC.radius,baseC.delta,baseC.scanRadius,baseC.threshold,baseC.allowance⟩
  have cg:=seed_reserve_round_controls cb eg
  have cf:RoundControls p f:=⟨cg.level,cg.radius,cg.delta,cg.scanRadius,cg.threshold,cg.allowance⟩
  refine ⟨_,a.indices 31,f,D,execute_sequence _ _ _ _ _ _ _ runA ha joined,halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,
    (by simpa only [dim,routeTop] using res.frontier),cf,growing,memBehind,hold,data,bank,nd,pending,ct,sameCap,front,room,X,W,P,Hh,head,evals,move,keep,floor⟩
  change u+1+(5+1+v)≤_;omega
end NLARootBatch.ReferenceStarter
end
