module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllOriginalLabelsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPreparedQueryInputsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryCoordinateFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOrientationAdditionalPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
theorem execute_signed_orientation {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    PreparedSignQuery a level side (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen sig raw nom →
    ∃ t f,execute (signUseOrientation side) t a=some f ∧ Halted (signUseOrientation side) f ∧ t≤124000*p.n*p.L+10 ∧
      f.indices 31=a.indices 31+2*p.n ∧ f.indices (queryCoordinatePort side)=a.indices 31 ∧
      (∀ i:Fin p.n,∀ part:Bool,f.memory (signPairAt (a.indices 31) i+(if part then 1 else 0))=
        signReferenceSum sig nom side part (physicalX p.n ref) (physicalW p.n ref) level i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈[114003,114352,120002,120003,120004,130803,130804,130805,130806,177002,177003,177004,
        178110,178111,178240,178241,179060,179061,179062,179063,180000,180012,180013,183040,183041] →
        k≠queryCoordinatePort side → f.indices k=a.indices k:=by
  intro level initial
  let c:={signStartedQuery side a with pc:=0}
  obtain ⟨beginRun,beginH,_,_,_,_,_,dst,coord,front,memory,_,ix⟩:=start_signed_query side a pc
  obtain ⟨inputs,zero,count,unit⟩:=ready_to_query pc initial
  obtain ⟨u,f,run,hg,ut,_,fr,word,mem,ports⟩:=query_all_original_labels obs flag side c rfl frozen sig raw nom sg inputs zero count unit
  have kept:=query_keeps_coordinate_port side run
  have whole : execute (signUseOrientation side) (9+1+u) a=some (relocateState (signStartQuery side).length f):=
    execute_sequence _ _ _ _ _ _ _ beginRun beginH run
  have ext:=single_orientation_extra_frame side whole
  have dst' : c.indices 179013=a.indices 31:=dst
  refine ⟨_,_,whole,halted_sequence _ _ _ hg,by omega,fr.trans (front.trans (by rw [initial.dim])),kept.trans coord,?_,?_,?_⟩
  · intro i part;change f.memory _=_;rw [←dst'];exact word i part
  · intro x hx;exact (mem _ (dst'.symm ▸ hx)).trans (congrFun memory x)
  · intro k hk ne
    by_cases low : k∈[114003,114352,120002,120003,120004,180000,180012,180013]
    · have eq : c.indices k=a.indices k:=ix k (by simp at low;simp;omega)
      exact (ports k (by simp [signQueryPorts] at low ⊢;omega) (by simp at low;omega)).trans eq
    · exact ext k (by simp at hk low ⊢;omega) ne
end NLARootBatch.Packed
end
