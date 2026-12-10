module

public import SpectralRegularisation.Implementation.RootBatchLoggedAcceptedPatchWork
public import SpectralRegularisation.Implementation.RootBatchQRSignExecutedPencilAdvanceRelativeWork
public import SpectralRegularisation.Implementation.RootBatchPencilLoggedPhaseRelativeWork

@[expose] public section

/-! Reuses the physical program and proof of RootBatchQRSignExecutedPencilAdvanceWork while retaining the old characteristic-polynomial value at each reference pole. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors NLABalancedRecoveryStageSequence
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram NLAExternalUniformMatrixBackend
  NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.Log NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector
theorem cached_signs_with_patch {p : Parameters} {A U : CMatrix p.n} {j : ℕ} {ref ready sel : MachineState}
    (obs : RoundObservation p A U j ref ready sel) (flag : sel.indices 114016=2) {r l B k : ℕ} (backend : UniformBackend)
    (D : SourceData p.n r l) (E : CMatrix p.n) (m : ℕ) (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (M : Bool→ℕ→ℕ→ℤ) :
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let raw:=rawBase m p.n (a.indices 177002)
    let nom:=nomBase m p.n (a.indices 177002)
    let base:=recordBase p.n B 1
    let B0:=X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B a.memory))*W
    let E0:=proxyMatrix E base k a.memory
    OriginalReferenceCaches a levels X W (physicalValues p.n ref) frozen → a.indices 177003=p.n → a.indices 177004=m →
    GainBank p D.B E0 m a raw nom → StoredPencilEntries p D X W B k a → (∀ i,‖D.eigenvals i‖≤2) →
    StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M a → a.registers 131163=penaltyMesh p →
    (∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ)) →
    (∀ side,∀ i j : Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p) →
    recordBase p.n base k+6*p.n+2≤a.indices 177002 →
    ∃ (cost Ab degree prep w v t u : ℕ) (inputs f : MachineState) (c z : ℂ),
      execute signedPencilInputs cost a=some inputs ∧ Halted signedPencilInputs inputs ∧
      execute (signedPencilAdvance backend) (cost+1+(prep+1+(w+1+(v+1+(t+1+u))))) a=some f ∧ Halted (signedPencilAdvance backend) f ∧
      cost≤248000*p.n*p.L+44 ∧
      (∃ room : recordBase p.n B (k+1) ≤ inputs.indices 31,prep≤18+1+(factorsClock (arenaOf _ _ _ _ room)+11)+3) ∧
      w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧ v≤clock 32 p.n (k+1)+18 ∧
      (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+NLAFastComputedPhaseRuntime.costBound 7 Ab degree (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      PhaseChoice p ⟨D.B,E0⟩ (actualDirection X W inputs) (nominalDirection p.n inputs) Ab c z ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*z) • actualDirection X W inputs ∧
      proxyMatrix E base (k+1) f.memory=E0+((p.radius:ℂ)*z) • nominalDirection p.n inputs ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-(proxyMatrix E base (k+1) f.memory-E0))≤eta p ∧
      potential p ⟨currentMatrix B0 X W base (k+1) f.memory,proxyMatrix E base (k+1) f.memory⟩≥potential p ⟨D.B,E0⟩+(m:ℝ)/25 ∧
      (∀ i,‖D.B.charpoly.eval (D.eigenvals i)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab))≤‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals i)‖) ∧
      ‖nominalLeft (inputTerm p.n inputs)-termLeft X (inputTerm p.n inputs)‖≤signEps p.n p.L ∧
      ‖nominalRight (inputTerm p.n inputs)-termRight W (inputTerm p.n inputs)‖≤signEps p.n p.L ∧
      ‖termLeft X (inputTerm p.n inputs)‖≤1 ∧ ‖nominalRight (inputTerm p.n inputs)‖≤1/2 ∧
      LogOutside p.n (recordBase p.n base k) (a.indices 31) a f ∧
      degree≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c:=by
  intro X W levels raw nom base B0 E0 cache n mword gain logbook roots planes mesh digits accurate reserve
  obtain ⟨cost,h,go,hg,ct,input,phase,packed,top,mesh0,back,grow,mem⟩:=
    signed_pencil_ready obs flag D E m a pc frozen M cache n mword gain logbook planes mesh
  let s:={h with pc:=0}
  have old : proxyMatrix E base k s.memory=E0:=back
  have seed : storedTerm p.n B s.memory=storedTerm p.n B a.memory:=by
    have e:=old_record_frame h.memory a.memory mem logbook.live (show 0<k+1 by omega)
    simpa only [recordBase,Nat.mul_zero,Nat.add_zero] using e
  have bank : GainBank p D.B (proxyMatrix E base k s.memory) m a raw nom:=by rw [old];exact gain
  have span : InputSpan p.n (s.indices 31) s:=⟨phase.span.a,phase.span.b,phase.span.u,phase.span.v⟩
  obtain ⟨a1,a2,a3,a4⟩:=phase.apart _ reserve
  have away : SourcesAway p.n (recordBase p.n base k) s:=⟨a1,a2,a3,a4⟩
  have resident : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M s:=
    ⟨packed.dim,packed.kb,packed.bias,packed.radix,packed.width,packed.tables,packed.cols,packed.biases,packed.rawLive,packed.nomLive⟩
  obtain ⟨ab,deg,pre,ws,vs,ts,us,f,c,z,run,hh,bp,bw,bv,bt,bu,rk,ch,moved,pmv,drift,profit,sep,patch,endA,endB⟩:=
    records_with_patch backend p D E X W obs.left_inverse s rfl input.dim input.count input.bank input.book input.live input.nodes input.roots roots
      input.current input.radius span away phase.left_error phase.right_error phase.left_size phase.right_size a raw nom bank M resident top.le
      digits mesh0 accurate phase.raw_v phase.scale_v phase.u phase.v input.level input.delta
  have b0 : X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B s.memory))*W=B0:=by rw [seed]
  change PhaseChoice p ⟨D.B,proxyMatrix E base k s.memory⟩ _ _ _ _ _ at ch
  rw [old] at ch
  have previous : proxyMatrix E (recordBase p.n B 1) k s.memory=E0:=old
  simp only [b0,previous] at moved pmv drift profit sep
  exact ⟨cost,ab,deg,pre,ws,vs,ts,us,h,_,c,z,go,hg,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,ct,⟨input.live,bp⟩,
    bw,bv,bt,bu,rk,ch,moved,pmv,drift,profit,sep,phase.left_error,phase.right_error,phase.left_size,phase.right_size,patch.before grow mem,endA,endB⟩
end NLARootBatch.Log.Pack
end
