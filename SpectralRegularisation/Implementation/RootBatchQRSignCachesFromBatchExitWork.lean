module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrepareReferencePairWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPhaseConsumerBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootMixedQR NLARootRecurrentSelector
def signBatchWithBothFactors:=sequenceProgram actualBatchFactors signPrepareReferencePair

theorem original_batch_sign_arenas {p : Parameters} {A B : CMatrix p.n} {j v : ℕ} {s ready selected : MachineState}
    (obs : RoundObservation p A B j s ready selected) (controls : RoundControls p s)
    (scan : execute secondSelector v {s with pc:=0}=some selected) (halt : Halted secondSelector selected) (flag : selected.indices 114016=2) :
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∃ (t u : ℕ) (h f : MachineState),execute actualBatchFactors t {selected with pc:=0}=some h ∧ Halted actualBatchFactors h ∧
      execute signBatchWithBothFactors (t+1+u) {selected with pc:=0}=some f ∧ Halted signBatchWithBothFactors f ∧
      t+1+u≤162000000*p.n^2*p.L ∧ f.indices 179060=h.indices 31 ∧
      f.indices 179061=signGroupArena (h.indices 31) p.n (groupCount lev) p.n ∧
      (∀ side:Bool,∀ g:Fin (groupCount lev),let base:=signGroupArena (f.indices (referenceSignCachePort side)) p.n g.val (runStart lev g)
        OriginalCacheAt f.memory base level side (physicalX p.n s) (physicalW p.n s) g ∧ signCacheTop base p.n (groupSize lev g)≤f.indices 31) ∧
      (∀ x,x<h.indices 31 → f.memory x=h.memory x) ∧
      (∀ k,k∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041] → f.indices k=h.indices k) ∧
      f.indices 180000=p.n ∧ f.indices 180012=groupCount lev ∧ f.indices 180013+5*p.n≤f.indices 31 ∧
      SourceView p.n level (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (f.indices 180013) f ∧
      ∀ g,StoredRun lev (f.indices 180013) g f.memory:=by
  intro level lev
  obtain ⟨t,h,_,_,_,_,go,hg,ct,_,_,_,_,_,_,_,count,view,directory,nd,room,_⟩:=usable_factors_from_batch_exit obs controls scan halt flag
  let c:={h with pc:=0}
  have src:=view.transport (g:=c) view.live (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨u,f,ex,hh,ut,b0,b1,top,data,mem,ports⟩:=prepare_both_sign_arenas obs flag c rfl (h.indices 180013) nd src room directory count
  have base : c.indices 31≤f.indices 179061:=by rw [b1];unfold signGroupArena;omega
  have front : c.indices 31≤f.indices 31:=by rw [top];unfold signGroupArena;omega
  have ptr:=ports 180013 (by decide)
  have freeze : c.indices 180013+5*groupCount lev≤c.indices 31:=by change h.indices 180013+5*groupCount lev≤h.indices 31;have:=count_le_dimension lev;omega
  have newSource : SourceView p.n level (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (f.indices 180013) f:=by
    rw [ptr];apply src.transport (src.live.trans front) (fun x hx=>mem x (hx.trans_le src.live));intro k hk;apply ports;simp at hk ⊢;omega
  have positive : 0<p.n^2*p.L:=by have:=p.order;have:=p.level_positive;positivity
  refine ⟨t,u,h,_,go,hg,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by nlinarith,b0,b1,data,mem,ports,
    (ports _ (by decide)).trans nd,(ports _ (by decide)).trans count,?_,?_,?_⟩
  · change f.indices 180013+5*p.n≤f.indices 31;rw [ptr];exact room.trans front
  · exact newSource.transport newSource.live (fun _ _=>rfl) (fun _ _=>rfl)
  · intro g;change StoredRun lev (f.indices 180013) g f.memory;rw [ptr];exact sign_stored_run_frame lev _ _ g freeze mem (directory g)
end NLARootBatch.Packed
end
