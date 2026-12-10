module

public import SpectralRegularisation.Implementation.RootBatchQRSignPencilDataTransportWork
public import SpectralRegularisation.Implementation.RootBatchQRSignCapWordFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignActualRawSpansWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
namespace NLARootBatch.Log.Pack
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors NLABalancedRecoveryStageSequence
  NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.Log NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector
def signedPencilInputs:=sequenceProgram phaseSignCoordinates termCapProgram

theorem signed_pencil_ready {p : Parameters} {A U : CMatrix p.n} {j : ℕ} {ref ready sel : MachineState}
    (obs : RoundObservation p A U j ref ready sel) (flag : sel.indices 114016=2) {r l B k : ℕ}
    (D : SourceData p.n r l) (E : CMatrix p.n) (m : ℕ) (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (M : Bool→ℕ→ℕ→ℤ) :
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let raw:=rawBase m p.n (a.indices 177002)
    let nom:=nomBase m p.n (a.indices 177002)
    let base:=recordBase p.n B 1
    OriginalReferenceCaches a levels X W (physicalValues p.n ref) frozen → a.indices 177003=p.n → a.indices 177004=m →
    GainBank p D.B (proxyMatrix E base k a.memory) m a raw nom → StoredPencilEntries p D X W B k a →
    StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M a → a.registers 131163=penaltyMesh p →
    ∃ t f, execute signedPencilInputs t a=some f ∧ Halted signedPencilInputs f ∧ t≤248000*p.n*p.L+44 ∧
      StoredPencilEntries p D X W B k f ∧ SignPhaseWords p X W f a raw nom ∧ PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧
      f.indices 131150=f.indices 31 ∧ f.registers 131163=penaltyMesh p ∧
      proxyMatrix E base k f.memory=proxyMatrix E base k a.memory ∧ a.indices 31≤f.indices 31 ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro X W levels raw nom base cache dim count bank input planes mesh
  obtain ⟨u,h,go,hg,uc,phase,grow,past⟩:=phase_words_from_gain obs flag D.B (proxyMatrix E base k a.memory) m a pc frozen cache dim count bank
  obtain ⟨_,_,rawspan,nomspan⟩:=phase_sign_pointer_spans obs flag D.B (proxyMatrix E base k a.memory) m a h pc frozen u cache dim count bank go hg
  let c:={h with pc:=0};let f:=relocateState phaseSignCoordinates.length (termCapState c)
  obtain ⟨ex,hh,cap,cm,cr,ix⟩:=set_phase_frontier c rfl
  have fm : f.memory=h.memory:=cm
  have reg : f.registers=h.registers:=cr
  have ports (i : ℕ) (q:i≠179078) (v:i≠131150):f.indices i=h.indices i:=ix i q v
  have top:=ports 31 (by decide) (by decide)
  have cmax : f.indices 131150=h.indices 31:=cap
  have control (i : ℕ) (hk:i∈heldPencilIndices):f.indices i=a.indices i:=
    (ports i (by simp [heldPencilIndices] at hk;omega) (by simp [heldPencilIndices] at hk;omega)).trans (coordinate_phase_indices go i hk)
  have scalar (i : ℕ) (hk:i∈heldPencilReals):f.registers i=a.registers i:=(congrFun reg i).trans (coordinate_phase_reals go i hk)
  have kept (x : ℕ) (hx:x<a.indices 31):f.memory x=a.memory x:=(congrFun fm x).trans (past x hx)
  have grown : a.indices 31≤f.indices 31:=grow.trans_eq top.symm
  have admissible : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M f:=planes.ready (grow.trans_eq cmax.symm) kept
    (fun i hk=>control i (by simp [heldPencilIndices] at hk ⊢;omega)) (fun i hk=>scalar i (by simp [heldPencilReals] at hk ⊢;omega))
    (by rw [cmax,ports 131166 (by decide) (by decide)];exact rawspan) (by rw [cmax,ports 131167 (by decide) (by decide)];exact nomspan)
  exact ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,input.transport grown kept control scalar,
    phase.set_frontier.relocate _,admissible,cmax.trans top.symm,(scalar _ (by decide)).trans mesh,input.proxy_same kept E,grown,kept⟩
end NLARootBatch.Log.Pack
end
