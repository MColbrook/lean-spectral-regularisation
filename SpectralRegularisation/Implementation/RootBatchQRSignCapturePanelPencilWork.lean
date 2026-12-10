module

public import SpectralRegularisation.Implementation.RootBatchQRSignCarryGainAndCacheWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyTablePreservationWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilDataTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ReferenceTransport
theorem captured_pencil_and_cache {p:Parameters} {r l B k:ℕ} {D:SourceData p.n r l} {X W:CMatrix p.n}
    {level:Fin p.n→ℕ} {values:Fin p.n→ℂ} {frozen:ℕ} {M:Bool→ℕ→ℕ→ℤ} (E:CMatrix p.n) (m:ℕ) (orig s:MachineState)
    (pc:s.pc=0) (caches:OriginalReferenceCaches orig level X W values frozen) (book:StoredPencilEntries p D X W B k orig)
    (planes:StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M orig) (origin:orig.indices 31≤s.indices 177002)
    (mem:∀ x,x<orig.indices 31 → s.memory x=orig.memory x) (src:∀ i,i∈retainedSigningPorts → s.indices i=orig.indices i)
    (idx:∀ i,i∈heldPencilIndices → s.indices i=orig.indices i) (reg:∀ i,i∈heldPencilReals → s.registers i=orig.registers i)
    (gain:GainBank p D.B (proxyMatrix E (recordBase p.n B 1) k orig.memory) m s (rawBase m p.n (s.indices 177002)) (nomBase m p.n (s.indices 177002))) :
    let c:={signedArenaCaptured s with pc:=0}
    OriginalReferenceCaches c level X W values frozen ∧ StoredPencilEntries p D X W B k c ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M c ∧
      GainBank p D.B (proxyMatrix E (recordBase p.n B 1) k c.memory) m c (rawBase m p.n (c.indices 177002)) (nomBase m p.n (c.indices 177002)) ∧
      c.registers 131163=orig.registers 131163 ∧ c.indices 177002=s.indices 177002 ∧ c.indices 177003=s.indices 177003 ∧ c.indices 177004=s.indices 177004 ∧
      orig.indices 31≤c.indices 31 ∧ ∀ i,i<orig.indices 31 → c.memory i=orig.memory i:=by
  intro c;obtain ⟨_,_,front,cm,cr,ix⟩:=recover_sign_arena s pc
  have old : orig.indices 31≤c.indices 31:=by change _≤(signedArenaCaptured s).indices 31;rw [front];omega
  have words (i:ℕ) (hi:i<orig.indices 31):c.memory i=orig.memory i:=(congrFun cm i).trans (mem i hi)
  have I (i:ℕ) (hi:i∈heldPencilIndices):c.indices i=orig.indices i:=(ix i (by simp [heldPencilIndices] at hi;omega)).trans (idx i hi)
  have R (i:ℕ) (hi:i∈heldPencilReals):c.registers i=orig.registers i:=(congrFun cr i).trans (reg i hi)
  have cap:=capture_gain_with_protected_cache pc caches origin mem src
  have pl:=planes.transport old words (fun i hi=>I i (by simp [heldPencilIndices] at hi ⊢;omega)) (fun i hi=>R i (by simp [heldPencilReals] at hi ⊢;omega))
  have same : proxyMatrix E (recordBase p.n B 1) k c.memory=proxyMatrix E (recordBase p.n B 1) k orig.memory:=book.proxy_same words E
  have base : c.indices 177002=s.indices 177002:=ix 177002 (by decide)
  exact ⟨cap,book.transport old words I R,pl,by rw [same,base];exact gain_bank_transport_memory gain cm,R _ (by decide),base,
    ix 177003 (by decide),ix 177004 (by decide),old,words⟩
end NLARootBatch.Log.Pack
end
