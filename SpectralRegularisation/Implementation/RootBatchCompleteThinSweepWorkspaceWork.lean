module

public import SpectralRegularisation.Implementation.RootBatchOneThinGroupHeapBoundWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInstallFramedGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.GroupDriver
theorem complete_thin_sweep_workspace {p:Parameters}{r l F G:ℕ}(D:SourceData p.n r l)(ready:MachineState)
    (left:Bool)(width:numeratorWidth left r l≤p.n)(s:MachineState)(pc:s.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    let N:=groupCount lev
    let table:=s.indices 180013
    let active:=s.indices (descriptorBasePort left)
    let floor:=s.indices 183049
    s.indices 178100=p.n → s.indices 180012=N → F≤active → G≤active → table+5*N≤active → active+21*N≤floor →
    floor≤s.indices 31 → SourceView p.n lv D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s →
    (∀g,StoredRun lev table g s.memory) → ∀{t f},execute (countedGroups (constructThinGroup left)) t s=some f →
    Halted (countedGroups (constructThinGroup left)) f → f.indices 31≤s.indices 31+N*(200*(p.n+1)^2):=by
  intro lv lev N table active floor dim count fv gv dir area room view raw rows t f run halt
  let bound:=200*(p.n+1)^2
  let I:=fun j a=>ThinSweepState left D lv F G table active floor j s.memory a ∧ a.indices 31≤s.indices 31+j*bound
  have inv: I 0 s:=⟨⟨dim,rfl,rfl,rfl,room,view,raw,rows,fun _ _=>rfl,fun _ _ _=>rfl,fun _ h=>by omega⟩,by simp⟩
  have fr:=group_counter_frame s
  have init:I 0 (groupStart s):=⟨inv.1.after_pc_counter fr.1 fr.2.2.1,by
    change (groupStart s).indices 31≤_;rw [fr.2.2.1 _ (by decide) (by decide)];simp⟩
  have st:StepContract (constructThinGroup left) N I (thinPriceAt D left lv):=by
    intro j hj a atj present
    obtain ⟨mid,f,ex,hf,num,all,one,next,cost⟩:=actual_thin_group_step D ready left s.memory fv gv dir area j hj a atj present.1
    let g:Fin N:=⟨j,hj⟩
    have ptr:descriptorPointer left a=active+21*j:=by unfold descriptorPointer;rw [present.1.side,atj.number]
    have hi:=present.1.live
    have row:StoredRun lev (a.indices 180013) g a.memory:=present.1.table ▸ present.1.directory g
    have sz:=one_thin_group_space D ready left width g a f atj.pc present.1.dim atj.number row
      (by change a.indices 180013+5*j+5≤a.indices 31;rw [present.1.table];omega) (by rw [ptr];omega)
      present.1.view present.1.numerators (gv.trans (by omega)) ex hf
    have nextbound:(NLARootBatch.GroupDriver.afterGroup f).indices 31≤s.indices 31+(j+1)*bound:=by
      rw [NLARootBatch.GroupDriver.after_group_index_frame f 31 (by decide),Nat.add_mul,one_mul]
      change f.indices 31≤a.indices 31+bound at sz
      have pre:=present.2
      omega
    exact ⟨mid,f,ex,hf,num,all,one,⟨next,nextbound⟩,cost⟩
  obtain ⟨times,last,len,path,head,res,go,hg,cost⟩:=execute_counted_groups (constructThinGroup left) N I _ st s pc count init
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ run go halt hg).2
  rw [eq];exact res.2
end NLARootBatch.ReferenceTransport
end
