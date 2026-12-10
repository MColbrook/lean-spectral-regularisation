module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllLevelRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetReloadFinestWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def finalNearSearch:=sequenceProgram reloadFinestTarget searchLocalNear
def targetSelectionProgram:=sequenceProgram targetRecordScan finalNearSearch
def targetSearchI(j:ℕ):Prop:=recordStepIKept j ∧ windowIndexKept j ∧ ordinalIKept j ∧ j∉[185240,193220,193221,190345,193234] ∧ (j<193216 ∨ 193218<j)
def targetSearchR(j:ℕ):Prop:=recordStepRKept j ∧ windowRealKept j ∧ ordinalRKept j ∧ j∉[190368,193235,190495,190496]
instance(j:ℕ):Decidable (targetSearchI j):=inferInstanceAs (Decidable (_∧_∧_∧_∧_))
instance(j:ℕ):Decidable (targetSearchR j):=inferInstanceAs (Decidable (_∧_∧_∧_))
theorem actual_target_selection {k τ start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:TargetScanGeometry x z (τ+14) start frozen a)(level:a.indices 190345=0)
    (radix:a.registers 190368=1)(count:a.indices 193227=(τ+14)+1)(rad:∀ i,‖x i‖≤2)
    (sep:∀ i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖):
    let T:=τ+14
    ∃ t f,execute targetSelectionProgram t a=some f ∧ Halted targetSelectionProgram f ∧
      t≤(T+1)*(1681*(27*Nat.clog 2 (k+1)+202)+16)+1681*(16*Nat.clog 2 (k+1)+66)+95+11*Nat.clog 2 (k+1) ∧
      TargetRecordsAt x z T (a.indices 31) (T+1) f ∧ NearChoice x z T f ∧
      a.indices 31+4*((T+1)*1681)≤f.indices 31 ∧ f.indices 31≤a.indices 31+4*((T+1)*1681)+1 ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ j,targetSearchI j → f.indices j=a.indices j) ∧ ∀ j,targetSearchR j → f.registers j=a.registers j:=by
  intro T
  obtain ⟨u,b,scan,hb,bill,_,rx,top,src,records,old,bi,br⟩:=all_target_records a pc ctx level radix count rad
  let c:MachineState:={b with pc:=0}
  have ctx':TargetScanGeometry x z T start frozen c:=src.transport (f:=c) src.present (fun _ _=>rfl) (fun _ _=>rfl) rfl
  obtain ⟨d,reload,hd,ready,scene,dm,di,dr⟩:=reload_finest_target c rfl ctx' rx
  let e:MachineState:={d with pc:=0}
  obtain ⟨v,f,go,hf,cost,choice,grow,cap,mem,ix,re⟩:=search_local_near x z start e rfl (ready.at_pc 0)
    scene.maxDepth scene.point rad (scene.pathRoom.trans scene.present) scene.paths sep
  have etop:e.indices 31=b.indices 31:=di _ (by decide) (by decide) (by decide)
  have em:e.memory=b.memory:=dm
  have records':TargetRecordsAt x z T (a.indices 31) (T+1) f:=by
    intro h valid j bound
    apply (records h valid j bound).copy
    intro y _ hi
    have small:j<1681:=by rwa [(list_stencil 20).2.2] at bound
    have yfit:y<e.indices 31:=by rw [etop,top];omega
    exact (mem y yfit).trans (congrFun em y)
  have r:=execute_sequence _ _ _ _ _ _ _ reload hd go
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ scan hb r,halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    by change u+1+(12+1+v)≤_;dsimp [T];omega,records',choice,?_,?_,?_,?_,?_⟩
  · change _≤f.indices 31;rw [etop,top] at grow;exact grow
  · change f.indices 31≤_;rw [etop,top] at cap;exact cap
  · intro y prev;exact (mem y (by rw [etop,top];omega)).trans ((congrFun em y).trans (old y prev))
  · intro j safe;obtain ⟨b0,w,o,keep,band⟩:=safe;simp at keep
    exact (ix j w o (by tauto) (by tauto) (by tauto)).trans ((di j (by tauto) (by tauto) band).trans (bi j b0))
  · intro j safe;obtain ⟨b0,w,o,keep⟩:=safe;simp at keep
    exact (re j w o).trans ((dr j (by tauto) (by tauto) (by tauto) (by tauto)).trans (br j b0))
end NLARootBatch.LocalTarget
end
