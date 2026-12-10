module

public import SpectralRegularisation.Implementation.RootBatchGrowingCacheReadPortsWork
public import SpectralRegularisation.Implementation.RootBatchMatchedGrowingRootsFromRecordsWork
public import SpectralRegularisation.Implementation.RootBatchGrowingRootResultFrameWork
public import SpectralRegularisation.Implementation.RootBatchGrowingSourceQueryPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24576
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLALocalIterationImplicitReference
open scoped Matrix.Norms.L2Operator
theorem fresh_roots_with_head_ports {p:Parameters}{k r l B:ℕ}(a:MachineState)(pc:a.pc=0)(D:SourceData p.n r l)
    (dim:a.indices 130800=p.n)(cnt:a.indices 130802=k)(bank:a.indices 131202=B)(hL:a.indices 91010=p.L)(dh:D.H=H p)
    (live:recordBase p.n B (k+1)≤a.indices 31)(nodes:a.indices 131141+2*p.n≤a.indices 31)
    (xvec:a.indices 130803+2*p.n≤a.indices 31)(yvec:a.indices 130804+2*p.n≤a.indices 31)
    (xspan:a.indices 120002+2*p.n*p.n≤a.indices 31)(wspan:a.indices 120003+2*p.n*p.n≤a.indices 31)
    (xword:NLALocalIterationStoredReference.squareWords p.n (a.indices 120002) a.memory=D.X₀)
    (wword:NLALocalIterationStoredReference.squareWords p.n (a.indices 120003) a.memory=D.W₀)
    (poles:lambdaVector p.n (a.indices 131141) a.memory=D.eigenvals)
    (matrix:D.B=D.X₀*(Matrix.diagonal D.eigenvals+∑ j:Fin (k+1),coord (ledgerTerms (storedTerm p.n B a.memory) (recordBase p.n B 1) k a.memory j))*D.W₀)
    (inv:D.W₀*D.X₀=1)(norm:‖D.B‖≤2)(oldnorm:∀i,‖D.eigenvals i‖≤2):
    let arena:=arenaOf _ _ _ _ live
    ∃ (t:ℕ)(f entry:MachineState)(D':SourceData p.n r l),
      execute growingRoot t a=some f ∧ Halted growingRoot f ∧
      (t:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0} ∧
      RootInputs p.n (k+1) (a.indices 131141) arena.K arena.L arena.R (a.indices 120002) (a.indices 120003) (arena.R+2*p.n*(k+1)) entry ∧
      D'.B=D.B ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀ ∧ D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.H=D.H ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀k,k∈sourceQueryPorts → f.indices k=a.indices k) ∧
      (∀i,i∈persistentHeadPorts → f.indices i=a.indices i) ∧
      f.indices 96081+2*p.n=f.indices 31 ∧ f.indices 31=rootFront (arena.R+2*p.n*(k+1)) p.n ∧
      ∀i,‖NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val-D'.μ i‖≤eta p*(D'.H⁻¹)^(100*p.n):=by
  intro arena
  obtain ⟨v,b,prep,hp,ptime,fr,top,port,K,L,R⟩:=ready_from_log a pc dim cnt bank live nodes xvec yvec
  have pi:=pencil_reference_ports prep
  have px:b.indices 120002=a.indices 120002:=pi _ (by decide)
  have pw:b.indices 120003=a.indices 120003:=pi _ (by decide)
  let c:={b with pc:=0}
  have pcport:PencilPorts _ _ _ _ _ _ _ _ _ c:=⟨port.dim,port.rank,port.node,port.weight,port.left,port.right,port.xptr,port.yptr,port.arena,port.muLive,port.weightLive,port.leftLive,port.rightLive,port.xLive,port.yLive⟩
  obtain ⟨e,route,he,mem,_,abi,keep⟩:=route_growing_pencil c rfl pcport
  change RootInputs _ _ _ _ _ _ (b.indices 120002) (b.indices 120003) _ e at abi
  rw [px,pw] at abi
  let terms:=ledgerTerms (storedTerm p.n B b.memory) (recordBase p.n B 1) k b.memory
  have tr:terms=ledgerTerms (storedTerm p.n B a.memory) (recordBase p.n B 1) k a.memory:=terms_before live fr.mem
  have mat:D.B=D.X₀*(Matrix.diagonal D.eigenvals+∑ j,coord (terms j))*D.W₀:=by rw [tr];exact matrix
  have old:a.indices 31≤arena.R+2*p.n*(k+1):=by rw [←top];exact fr.scratch
  have em:e.memory=b.memory:=mem
  have frame(z:ℕ)(hz:z<a.indices 31):e.memory z=a.memory z:=(congrFun em z).trans (fr.mem z hz)
  have len:e.indices 91010=p.L:=(keep _ (by decide)).trans ((pi _ (by decide)).trans hL)
  obtain ⟨u,f,D',run,hh,clock,certificate,b0,x0,w0,e0,q0,f0,s0,h0,err⟩:=
    aligned_source_at_packed_pencil e abi p rfl len D dh terms mat
      ⟨port.muLive,port.weightLive,port.leftLive,port.rightLive,xspan.trans old,wspan.trans old⟩
      ((square_before xspan frame).trans xword) ((square_before wspan frame).trans wword) ((nodes_before nodes frame).trans poles)
      (by rw [em];exact K) (by rw [em];exact L) (by rw [em];exact R) inv norm oldnorm
  have rabi:RootInputs p.n (k+1) _ _ _ _ _ _ _ {e with pc:=0}:=⟨abi.size,abi.width,abi.nodes,abi.core,abi.left,abi.right,abi.x,abi.w,abi.front⟩
  obtain ⟨rootAt,freeAt,oldMem,oldNat,_⟩:=root_result_frame (b:=e) abi certificate
  have carry(v:ℕ)(hv:v∈sourceQueryPorts):f.indices v=a.indices v:=by
    have hi:=source_query_above hv
    have db:b.indices v=a.indices v:=pencil_query_ports prep v hv
    exact (oldNat v hi).trans ((keep v (by omega)).trans db)
  have geo(i:ℕ)(hi:i∈persistentHeadPorts):f.indices i=a.indices i:=by
    have bound:=cache_port_high hi
    exact (oldNat i bound).trans ((keep i (by omega)).trans (pencil_keeps_head_reads prep i hi))
  have lowMem(z:ℕ)(lt:z<a.indices 31):f.memory z=a.memory z:=(oldMem _ (lt_of_lt_of_le lt old)).trans (frame z lt)
  have nodeRoom:f.indices 96081+2*p.n=f.indices 31:=by rw [rootAt,freeAt];rfl
  refine ⟨_,_,e,D',execute_sequence readyFactors _ _ _ _ _ _ prep hp (execute_sequence (program rootFromPencilArgs) _ _ _ _ _ _ route he run),
    halted_sequence _ _ _ (halted_sequence _ _ _ hh),?_,abi,b0,x0,w0,e0,q0,f0,s0,h0,lowMem,carry,geo,nodeRoom,freeAt,err⟩
  change ((v+1+(10+1+u):ℕ):ℝ)≤_
  change v≤18+1+(factorsClock arena+11)+3 at ptime
  have bound:v+12≤18+1+(factorsClock arena+11)+3+12:=Nat.add_le_add_right ptime 12
  have castBound:((v+12:ℕ):ℝ)≤((18+1+(factorsClock arena+11)+3+12:ℕ):ℝ):=by exact_mod_cast bound
  calc
    _ = ((v+12:ℕ):ℝ)+(u:ℝ) := by push_cast;ring
    _ ≤ _ := add_le_add castBound clock
end NLARootBatch.Log.Pack
end
