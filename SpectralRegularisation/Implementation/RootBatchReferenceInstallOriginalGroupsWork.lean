module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFramedSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLAResolventTrueVectors
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem install_original_thin_groups {p : Parameters} {r l F G : ℕ} (D : SourceData p.n r l) (ready : MachineState)
    (left : Bool) (s : MachineState) (pc : s.pc=0) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    let table:=s.indices 180013
    let active:=s.indices (descriptorBasePort left)
    let floor:=s.indices 183049
    s.indices 178100=p.n → s.indices 180012=N →
    F≤active → G≤active → table+5*N≤active → active+21*N≤floor → floor≤s.indices 31 →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s →
    (∀ g,StoredRun lev table g s.memory) →
    ∃ (times : List ℕ) (last : MachineState),
      let body:=constructThinGroup left
      let out:=countedExit body last
      times.length=N ∧ ExecutedGroups body (groupStart s) times last ∧
      execute (countedGroups body) (times.sum+2*N+4) s=some out ∧ Halted (countedGroups body) out ∧
      out.indices 181220=N ∧ out.indices 180012=N ∧
      ThinSweepState left D levels F G table active floor N s.memory out ∧
      s.indices 31≤out.indices 31 ∧
      (∀ x,x<s.indices 31 → (∀ g : Fin N,∀ i,isThinOffset i → x≠active+21*g.val+i) → out.memory x=s.memory x) ∧
      (∀ g : Fin N,OriginalReadableThin left D levels (active+21*g.val) (runStart lev g) (groupSize lev g)
        (2^groupLevel lev g) floor (out.indices 31) out.memory) ∧
      times.sum≤∑ j∈Finset.range N,thinPriceAt D left levels j := by
  intro levels lev N table active floor dim count FV GV dir area room view raw groups
  let B:=constructThinGroup left
  let I:=fun j=>OriginalFramedSweep left D levels F G table active floor (s.indices 31) j s.memory
  have base : I 0 s:=by
    exact ⟨⟨dim,rfl,rfl,rfl,room,view,raw,groups,fun _ _=>rfl,fun _ _ _=>rfl,fun _ h=>by omega⟩,le_rfl,fun _ _ _=>rfl,fun _ h=>by omega⟩
  have frame:=group_counter_frame s
  have initial : I 0 (groupStart s):=⟨base.1.after_pc_counter frame.1 frame.2.2.1,by change s.indices 31≤(groupStart s).indices 31; rw [frame.2.2.1 _ (by decide) (by decide)],fun x _ _=>congrFun frame.1 x,fun _ h=>by omega⟩
  have step:=actual_original_readable_step (F:=F) (G:=G) (original:=table) (active:=active) (floor:=floor) (incoming:=s.indices 31)
    D ready left s.memory FV GV dir area
  obtain ⟨times,last,len,path,head,result,ex,stop,cost⟩:=execute_counted_groups B N I _ step s pc count initial
  let out:=countedExit B last
  have final : ThinSweepState left D levels F G table active floor N s.memory out := result.1.after_pc_counter (f:=out) rfl (fun _ _ _=>rfl)
  exact ⟨times,last,len,path,ex,stop,head.number,head.count,final,result.2.1,result.2.2.1,fun g=>result.2.2.2 g g.isLt,cost⟩
end NLARootBatch.ReferenceTransport
end
