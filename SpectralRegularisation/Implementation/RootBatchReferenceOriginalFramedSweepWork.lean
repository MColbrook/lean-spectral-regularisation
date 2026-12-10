module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalReadableThinWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepStepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConstructOriginalThinWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector

def OriginalFramedSweep {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ) (F G original active floor incoming j : ℕ)
    (anchor : ℕ→ℝ) (s : MachineState) : Prop :=
  ThinSweepState left D levels F G original active floor j anchor s ∧ incoming≤s.indices 31 ∧
  (∀ x,x < incoming → (∀ k : Fin (groupCount (orderedLevel levels)),∀ i,isThinOffset i → x≠active+21*k.val+i) → s.memory x=anchor x) ∧ ∀ k : Fin (groupCount (orderedLevel levels)),k.val<j →
    OriginalReadableThin left D levels (active+21*k.val) (runStart (orderedLevel levels) k) (groupSize (orderedLevel levels) k)
      (2^groupLevel (orderedLevel levels) k) floor (s.indices 31) s.memory

theorem actual_original_readable_step {p : Parameters} {r l F G original active floor incoming : ℕ} (D : SourceData p.n r l)
    (ready : MachineState) (left : Bool) (anchor : ℕ→ℝ) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    F≤active → G≤active → original+5*groupCount lev≤active → active+21*groupCount lev≤floor →
    StepContract (constructThinGroup left) (groupCount lev)
      (fun j=>OriginalFramedSweep left D levels F G original active floor incoming j anchor) (thinPriceAt D left levels) := by
  intro levels lev FV GV dir arena j hj s atj pair
  obtain ⟨state,before,old,history⟩:=pair
  obtain ⟨time,f,run,halt,num,count,one,invar,priced⟩:=actual_thin_group_step D ready left anchor FV GV dir arena j hj s atj state
  let g : Fin (groupCount lev):=⟨j,hj⟩
  have ptr : descriptorPointer left s=active+21*j:=by unfold descriptorPointer;rw [state.side,atj.number]
  have hi:=state.live
  have row : StoredRun lev (s.indices 180013) g s.memory:=state.table ▸ state.directory g
  obtain ⟨u,v,t,src,packed,out,q,U,_,_,ex,hx,fac,rows,width,origin,loc,ports,record,frame,_⟩:=
    construct_original_thin_group D ready left g s atj.pc state.dim atj.number row (by change s.indices 180013+5*j+5≤s.indices 31;rw [state.table];omega)
      (by rw [ptr];omega) state.view state.numerators (GV.trans (by omega))
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ run ex halt hx).2
  subst out
  have cap : s.indices 31≤f.indices 31:=(Nat.le_add_right ..).trans fac.exceptional_span
  rw [ptr] at record frame
  have current:=OriginalReadableThin.install hi (Nat.le_add_right ..) rows width origin loc ports record fac
  have front : (NLARootBatch.GroupDriver.afterGroup f).indices 31=f.indices 31:=after_group_index_frame f _ (by decide)
  refine ⟨time,f,run,halt,num,count,one,⟨invar,front ▸ before.trans cap,?_,?_⟩,priced⟩
  · intro x hx except
    exact (frame x (hx.trans_le before) (except g)).trans (old x hx except)
  intro k lim;change OriginalReadableThin _ _ _ _ _ _ _ _ ((NLARootBatch.GroupDriver.afterGroup f).indices 31) f.memory
  rw [front]
  by_cases eq : k=g
  · subst k;exact current
  · have distinct : k.val≠g.val:=fun h=>eq (Fin.ext h)
    change k.val≠j at distinct
    change k.val<j+1 at lim
    have prior : k.val<j:=by omega
    apply (history k prior).transport cap
    · intro i ii;have ci:=thin_offset_lt ii;have kb:=k.isLt
      apply frame _ (by omega)
      intro r hr;have cr:=thin_offset_lt hr;omega
    · intro x lo within;apply frame x within
      intro i ii;have ci:=thin_offset_lt ii;omega
end NLARootBatch.ReferenceTransport
end
