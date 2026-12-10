module

public import SpectralRegularisation.Implementation.RootAssemblyObservedRecursivePacketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator

def stretchAndPack {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend):=
  sequenceProgram (scanAfterStretch sch be) roundPacket

attribute [local irreducible] individualStretch secondSelector roundPacket

/-- A single program follows any finite run of consecutive individual updates,
rescans the resulting reference, and on the positive retained branch writes
the exact literal recursive problem. -/
theorem individual_stretch_to_child {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {b:MachineState}
    (acc:accelerated p) (h:StoredRound p A base j b) (ctl:RoundControls p b):
    ∃ (t k v:ℕ) (last ready f:MachineState),
      execute (individualStretch sch be) t {b with pc:=0}=some last ∧ IndividualCheckpoint p A base k last ∧ k<T p ∧
      execute secondSelector v {last with pc:=0}=some f ∧ Halted secondSelector f ∧ RoundObservation p A base k last ready f ∧
      execute (scanAfterStretch sch be) (t+1+v) {b with pc:=0}=some (relocateState (individualStretch sch be).length f) ∧
      f.indices 114016≠1 ∧ (f.indices 114016=0 → 0<f.indices 114013 →
        ∃ (u m:ℕ) (parent packed:MachineState),
          execute (stretchAndPack sch be) (t+1+v+1+u) {b with pc:=0}=
            some (relocateState (scanAfterStretch sch be).length packed) ∧
          Halted (stretchAndPack sch be) (relocateState (scanAfterStretch sch be).length packed) ∧
          u≤2250*(p.n+1)^3 ∧ m+f.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧
          (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
          packed.indices 150083=p.n-m ∧ ParentData p.n m f parent ∧ OrderedPlacement p.n parent packed ∧
          parent.registers 90000=p.delta ∧ Receiver p.n m parent packed ∧ ‖childMatrix p.n m parent‖≤1) :=by
  obtain ⟨t,k,last,ex,hx,limit,cp,stop⟩:=compiled_individual_stretch sch hq be adopt acc h ctl
  obtain ⟨v,r,f,ev,hv,_,obs⟩:=scan_stored_round cp.stored cp.controls
  have before:=execute_sequence (individualStretch sch be) secondSelector {b with pc:=0} last f t v ex hx ev
  have hbefore:Halted (scanAfterStretch sch be) (relocateState (individualStretch sch be).length f):=halted_sequence _ _ _ hv
  have word:=checkpoint_flag cp obs
  refine ⟨t,k,v,last,r,f,ex,cp,limit,ev,hv,obs,before,word ▸ stop,?_⟩
  intro flag bad
  obtain ⟨u,packed,parent,m,eu,hu,cu,cm,pos,small,d0,d1,nword,data,place,tol,rx,norm,_⟩:=
    current_recursive_packet obs cp.controls ev hv acc flag bad
  have finish:=execute_sequence (scanAfterStretch sch be) roundPacket {b with pc:=0}
    (relocateState (individualStretch sch be).length f) packed (t+1+v) u before hbefore eu
  exact ⟨u,m,parent,packed,finish,halted_sequence _ _ _ hu,cu,cm,pos,small,d0,d1,nword,data,place,tol,rx,norm⟩
end NLARootIndividualReference
end
