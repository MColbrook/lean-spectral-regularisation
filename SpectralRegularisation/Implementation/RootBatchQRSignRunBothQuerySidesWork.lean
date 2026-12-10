module

public import SpectralRegularisation.Implementation.RootBatchQRSignRunOneOrientationWork
public import SpectralRegularisation.Implementation.RootBatchQRSignCarryPreparedWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signQueryReferencePair:=sequenceProgram (signUseOrientation false) (signUseOrientation true)

theorem execute_signed_pair {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    (∀ side:Bool,PreparedSignQuery a level side (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen sig raw nom) →
    ∃ t f,execute signQueryReferencePair t a=some f ∧ Halted signQueryReferencePair f ∧ t≤248000*p.n*p.L+21 ∧
      f.indices 31=a.indices 31+4*p.n ∧ f.indices 130803=a.indices 31 ∧ f.indices 130804=a.indices 31+2*p.n ∧
      (∀ side part:Bool,∀ i:Fin p.n,f.memory (signPairAt (f.indices (queryCoordinatePort side)) i+(if part then 1 else 0))=
        signReferenceSum sig nom side part (physicalX p.n ref) (physicalW p.n ref) level i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈[114003,114352,120002,120003,120004,130805,130806,177002,177003,177004,
        178110,178111,178240,178241,179060,179061,179062,179063,180000,180012,180013,183040,183041] → f.indices k=a.indices k:=by
  intro level readySide
  obtain ⟨u,h,go,hg,ut,front,pt,w0,mem0,ports0⟩:=execute_signed_orientation obs flag false a pc frozen sig raw nom sg (readySide false)
  let c:={h with pc:=0}
  have cap : c.indices 31=a.indices 31+2*p.n:=front
  have grow : a.indices 31≤c.indices 31:=by omega
  have side1 : PreparedSignQuery c level true (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen sig raw nom:=
    (readySide true).transport grow mem0 (by intro k hk;apply ports0 <;> simp [referenceSignCachePort,queryRawPort,queryNomPort,queryCoordinatePort] at hk ⊢ <;> omega)
  obtain ⟨v,f,ex,hh,vt,fr,pt1,w1,mem1,ports1⟩:=execute_signed_orientation obs flag true c rfl frozen sig raw nom sg side1
  have ptr0 : f.indices 130803=a.indices 31:=(ports1 130803 (by decide) (by decide)).trans pt
  have ptr1 : f.indices 130804=c.indices 31:=pt1
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by nlinarith,?_,ptr0,ptr1.trans cap,?_,?_,?_⟩
  · change f.indices 31=_;rw [fr,cap];omega
  · intro side part i;cases side
    · change f.memory (signPairAt (f.indices 130803) i+_)=_;rw [ptr0]
      apply (mem1 _ _).trans (w0 i part)
      rw [cap];have lt:=i.isLt;unfold signPairAt;cases part <;> simp <;> omega
    · change f.memory (signPairAt (f.indices 130804) i+_)=_;rw [ptr1];exact w1 i part
  · intro x hx;exact (mem1 x (hx.trans_le grow)).trans (mem0 x hx)
  · intro k hk;exact (ports1 k (by simp at hk ⊢;omega) (by simp [queryCoordinatePort] at hk ⊢;omega)).trans
      (ports0 k (by simp at hk ⊢;omega) (by simp [queryCoordinatePort] at hk ⊢;omega))
end NLARootBatch.Packed
end
