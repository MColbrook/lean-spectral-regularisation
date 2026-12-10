module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupQueryStepWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupQueryTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
theorem query_all_original_labels {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    SignQueryInputs a level side (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen sig raw nom →
    a.indices 181220=0 → a.indices 180012=groupCount lev → a.indices 181239=1 →
    ∃ t f,execute (signQueryAll side) t a=some f ∧ Halted (signQueryAll side) f ∧ t≤124000*p.n*p.L ∧
      f.indices 181220=groupCount lev ∧ f.indices 31=a.indices 31 ∧
      (∀ i:Fin p.n,∀ part:Bool,f.memory (signPairAt (a.indices 179013) i+(if part then 1 else 0))=
        signReferenceSum sig nom side part (physicalX p.n ref) (physicalW p.n ref) level i) ∧
      (∀ x,x<a.indices 179013 → f.memory x=a.memory x) ∧ ∀ k,k∈signQueryPorts → k≠181220 → f.indices k=a.indices k:=by
  intro level lev inp zero cnt unit
  have init : SignQueryProgress a a level side (physicalX p.n ref) (physicalW p.n ref) sig nom 0:=
    ⟨fun _ _ _=>rfl,fun _ _=>rfl,rfl,fun _ h=>by omega⟩
  have body (i : ℕ) (s : MachineState) (lt : i<groupCount lev) (_ : s.pc=0) (rank : s.indices 181220=i)
      (amount : s.indices 180012=groupCount lev) (one : s.indices 181239=1)
      (cur : SignQueryProgress a s level side (physicalX p.n ref) (physicalW p.n ref) sig nom i):=
    advance_signed_query_round obs flag side a s frozen i sig raw nom sg inp lt rank amount one cur
  obtain ⟨t,f,go,stop,index,_,_,out,time⟩:=counted_by_cost (signQueryAll side) 181220 180012 181239
    0 1 ((signQueryDirectoryGroup side).length+1) (groupCount lev) (signQueryPrefix lev)
    (by decide) (by decide) (guard_at ..) (fun i s=>SignQueryProgress a s level side (physicalX p.n ref) (physicalW p.n ref) sig nom i)
    body (groupCount lev) 0 a (by omega) pc zero cnt unit init
  have span : p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have sum : (∑ i,2^(lev i))≤322*p.n*p.L:=by
    rw [show (∑ i,2^(lev i))=∑ i,2^(level i) from Equiv.sum_comp (sortedPermutation level) (fun i:Fin p.n=>(2:ℕ)^(level i))]
    exact (observed_batch_precision obs flag).1
  have price:=query_all_groups_price lev (by have:=p.order;omega) p.level_positive span sum
  have bd : t≤signQueryPrefix lev (groupCount lev)+1:=by simpa [signQueryPrefix] using time
  refine ⟨_,_,go,code_halted _ _ _ _ _ stop,bd.trans price,index,out.frontier,?_,out.previous,out.ctrl⟩
  intro i part;obtain ⟨g,j,eq⟩:=sign_labels_cover level i
  simpa only [eq] using out.output g g.isLt j part
end NLARootBatch.Packed
end
