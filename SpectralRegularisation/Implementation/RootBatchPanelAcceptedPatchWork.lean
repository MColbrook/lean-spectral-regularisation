module

public import SpectralRegularisation.Implementation.RootBatchSignedInputAcceptedPatchWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalPanelsThroughPencilWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilWindowWork

@[expose] public section

/-! Reuses the physical program and proof of RootBatchQRSignOriginalPanelsThroughPencilWork while retaining the old characteristic-polynomial value at each reference pole. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
theorem panel_signs_with_patch {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (a : MachineState) (pc : a.pc=0)
    (l : a.indices 177005=leftBase p.n m) (r : a.indices 177006=rightBase p.n m)
    (lp : a.indices 177001=a.indices 177002+leftBase p.n m) (rp : a.indices 177000=a.indices 177002+rightBase p.n m)
    (P Q : Fin m→ℝ) (pL : ∀ i,0<P i) (pR : ∀ i,0<Q i)
    (sL : ∀ i,P i≤4*‖trueRows D z pick ids i‖) (sR : ∀ i,Q i≤4*‖trueCols D z pick ids i‖)
    (L R : ℕ→PaperRow p.n)
    (LB : FrozenSelectedPanel a true L m) (RB : FrozenSelectedPanel a false R m)
    (ols : ∀ i : Fin m,LeftSourceRow (L i.val) D (z (ids i)) (pick.lr (ids i)) (P i))
    (ors : ∀ i : Fin m,RightSourceRow (R i.val) D (z (ids i)) (pick.rc (ids i)) (Q i))
    (zero : a.indices 143010=0) (one : a.indices 176997=1)
    (source : a.indices (selectedPanel true)=a.indices (sourcePort true 177018))
    (sorted : panelOffset (a.indices (directionPanel true)) p.n m≤a.indices (directionPanel false))
    (arena : a.indices 177011≤a.indices 177002)
    {j B k : ℕ} {originSeed current : CMatrix p.n} {ref ready chosen : MachineState}
    (obs : RoundObservation p originSeed current j ref ready chosen) (flag : chosen.indices 114016=2) (backend:UniformBackend)
    (orig : MachineState) (frozen : ℕ) (Hmat:Bool→ℕ→ℕ→ℤ) :
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let base:=recordBase p.n B 1
    let E0:=proxyMatrix E base k orig.memory
    let B0:=X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B orig.memory))*W
    OriginalReferenceCaches orig level X W (physicalValues p.n ref) frozen → StoredPencilEntries p D X W B k orig →
    StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) Hmat orig → orig.registers 131163=penaltyMesh p →
    (∀ i,‖D.eigenvals i‖≤2) → (∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤Hmat side i j ∧ Hmat side i j≤(penaltyHeight p:ℤ)) →
    (∀ side,∀ i j:Fin p.n,|penaltyMesh p*(Hmat side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p) →
    recordBase p.n base k+6*p.n+2≤a.indices 177002 → orig.indices 31≤a.indices 177011 →
    (∀ x,x<orig.indices 31 → a.memory x=orig.memory x) → (∀ i,i∈retainedSigningPorts → a.indices i=orig.indices i) →
    (∀ i,i∈heldPencilIndices → a.indices i=orig.indices i) → (∀ i,i∈heldPencilReals → a.registers i=orig.registers i) →
    ∃ (rows setup Ab degree prep w v t u:ℕ) (sig inputs f:MachineState) (c τ:ℂ),
      execute originalTableSigns rows a=some sig ∧ Halted originalTableSigns sig ∧
      execute (advanceSignedPanels backend) (rows+1+(1+1+(setup+1+(prep+1+(w+1+(v+1+(t+1+u))))))) a=some f ∧ Halted (advanceSignedPanels backend) f ∧
      rows≤rowCostPrefix L (a.indices (sourcePort true 177016)) m+rowCostPrefix R (a.indices (sourcePort false 177016)) m+3400*p.n*m+16 ∧
      setup≤248000*p.n*p.L+44 ∧ (∃ room : recordBase p.n B (k+1) ≤ inputs.indices 31,prep≤18+1+(factorsClock (arenaOf _ _ _ _ room)+11)+3) ∧
      w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧ v≤clock 32 p.n (k+1)+18 ∧
      (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+NLAFastComputedPhaseRuntime.costBound 7 Ab degree (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      PhaseChoice p ⟨D.B,E0⟩ (actualDirection X W inputs) (nominalDirection p.n inputs) Ab c τ ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*τ) • actualDirection X W inputs ∧
      proxyMatrix E base (k+1) f.memory=E0+((p.radius:ℂ)*τ) • nominalDirection p.n inputs ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-(proxyMatrix E base (k+1) f.memory-E0))≤eta p ∧
      potential p ⟨currentMatrix B0 X W base (k+1) f.memory,proxyMatrix E base (k+1) f.memory⟩≥potential p ⟨D.B,E0⟩+(m:ℝ)/25 ∧
      (∀ i,‖D.B.charpoly.eval (D.eigenvals i)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab))≤‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals i)‖) ∧
      ‖nominalLeft (inputTerm p.n inputs)-termLeft X (inputTerm p.n inputs)‖≤signEps p.n p.L ∧
      ‖nominalRight (inputTerm p.n inputs)-termRight W (inputTerm p.n inputs)‖≤signEps p.n p.L ∧
      ‖termLeft X (inputTerm p.n inputs)‖≤1 ∧ ‖nominalRight (inputTerm p.n inputs)‖≤1/2 ∧
      LogOutside p.n (recordBase p.n base k) (orig.indices 31) orig f ∧
      degree≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c:=by
  intro level X W base E0 B0 cached ledger planes mesh roots digits acc reserve low memA srcA idxA regA
  obtain ⟨rows,sig,go,hg,rowcost,kept,gain⟩:=original_tables_to_gain p D E0 z pick m size ids inj near score flags upper fast a pc
    l r lp rp P Q pL pR sL sR L R LB RB ols ors zero one source sorted arena
  let h:={sig with pc:=0}
  have SI:=stored_signs_keep_source_ports go
  have baseword : h.indices 177002=a.indices 177002:=SI 177002 (by decide)
  have gb : GainBank p D.B E0 m h (rawBase m p.n (h.indices 177002)) (nomBase m p.n (h.indices 177002)):=by
    rw [baseword];exact gain_bank_transport_memory gain rfl
  obtain ⟨cap,capH,_,_,_,_⟩:=recover_sign_arena h rfl
  let d:={signedArenaCaptured h with pc:=0}
  obtain ⟨refcache,log0,pair,bank,delta,ptr,nword,mword,origFront,frame⟩:=captured_pencil_and_cache E m orig h rfl cached ledger planes
    (by rw [baseword];exact low.trans arena) (fun x hx=>(kept x (hx.trans_le low)).trans (memA x hx))
    (fun i hi=>(SI i (by simp [retainedSigningPorts,originalSignsPorts] at hi ⊢;omega)).trans (srcA i hi))
    (fun i hi=>(panel_signs_pencil_indices go i hi).trans (idxA i hi)) (fun i hi=>(panel_signs_pencil_reals go i hi).trans (regA i hi)) gb
  have n : d.indices 177003=p.n:=nword.trans ((SI 177003 (by decide)).trans LB.dim)
  have m0 : d.indices 177004=m:=mword.trans ((SI 177004 (by decide)).trans LB.total)
  have reserved : recordBase p.n base k+6*p.n+2≤d.indices 177002:=by rw [show d.indices 177002=a.indices 177002 from ptr.trans baseword];exact reserve
  obtain ⟨setup,ab,de,pre,w,v,t,u,inputs,f,cb,phase,_,_,run,stop,sc,pb,wb,vb,tb,ub,rank,choice,move,pmove,drift,profit,sep,lu,rv,un,vn,patch,dg,eg⟩:=
    cached_signs_with_patch obs flag backend D E m d rfl frozen Hmat refcache n m0 bank log0 roots pair (delta.trans mesh) digits acc reserved
  have prior : proxyMatrix E (recordBase p.n B 1) k d.memory=E0:=ledger.proxy_same frame E
  have old:=old_record_frame d.memory orig.memory frame ledger.live (show 0<k+1 by omega)
  have seed : storedTerm p.n B d.memory=storedTerm p.n B orig.memory:=by simpa only [recordBase,Nat.mul_zero,Nat.add_zero] using old
  simp only [seed,prior] at choice move pmove drift profit sep
  have join:=execute_sequence _ _ _ _ _ _ _ cap capH run
  have endp:=halted_sequence captureSignedArena (signedPencilAdvance backend) f stop
  exact ⟨rows,setup,ab,de,pre,w,v,t,u,sig,inputs,_,cb,phase,go,hg,execute_sequence _ _ _ _ _ _ _ go hg join,
    halted_sequence _ _ _ endp,rowcost,sc,pb,wb,vb,tb,ub,rank,choice,move,pmove,drift,profit,sep,lu,rv,un,vn,patch.before origFront frame,dg,eg⟩
end NLARootBatch.Gather
end
