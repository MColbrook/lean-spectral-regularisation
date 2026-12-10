module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetQueryHeaderWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetResetLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourcePathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def launchTargetSearch:=sequenceProgram resetTargetLoop targetSelectionProgram
def queryAndSearch(side:Bool):=sequenceProgram (program (queryHeaderArgs side)) launchTargetSearch
def searchTailI(j:ℕ):Prop:=targetSearchI j ∧ j∉[190345,193233,193227]
instance(j:ℕ):Decidable (searchTailI j):=inferInstanceAs (Decidable (_∧_))
def searchTailR(j:ℕ):Prop:=targetSearchR j ∧ j≠190368
instance(j:ℕ):Decidable (searchTailR j):=inferInstanceAs (Decidable (_∧_))
theorem prepare_and_search {k τ start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}(side:Bool)(a:MachineState)(pc:a.pc=0)
    (ctx:TargetScanGeometry x z (τ+14) start frozen a)(rad:∀ i,‖x i‖≤2)
    (sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖):
    let T:=τ+14
    ∃ t f,execute (queryAndSearch side) t a=some f ∧ Halted (queryAndSearch side) f ∧
      t≤(T+1)*(1681*(27*Nat.clog 2 (k+1)+202)+16)+1681*(16*Nat.clog 2 (k+1)+66)+126+11*Nat.clog 2 (k+1) ∧
      TargetRecordsAt x z T (a.indices 31) (T+1) f ∧ NearChoice x z T f ∧
      a.indices 31+4*((T+1)*1681)≤f.indices 31 ∧ f.indices 31≤a.indices 31+4*((T+1)*1681)+1 ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ j,searchTailI j → f.indices j=(run (queryHeaderArgs side) a).indices j) ∧
      ∀ j,searchTailR j → f.registers j=a.registers j:=by
  intro T
  have hop:=program_correct (queryHeaderArgs side) a pc
  have hmem:=run_memory (queryHeaderArgs side) a
  have hregs:=run_reals (queryHeaderArgs side) a
  have hidx:=query_header_args side a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi⟩:=hidx
  generalize runEq:run (queryHeaderArgs side) a=b at hop hmem hregs hi ⊢
  let c:MachineState:={b with pc:=0}
  obtain ⟨d,dop,hd,zero,limit,one,dm,di,dr⟩:=reset_target_loop c rfl
  let e:MachineState:={d with pc:=0}
  have ei(j:ℕ)(ok:j∉[190345,193233,193227])(keep:j∉queryHeaderDst):e.indices j=a.indices j:=(di j ok).trans (hi j keep)
  have em:e.memory=a.memory:=dm.trans hmem
  have er(j:ℕ)(ok:j≠190368):e.registers j=a.registers j:=(dr j ok).trans (congrFun hregs j)
  have cz:e.indices 31=a.indices 31:=ei 31 (by decide) (by decide)
  have geo:TargetScanGeometry x z T start frozen e:=ctx.transport (by rw [cz];exact ctx.present) (fun y _=>congrFun em y)
    (fun j use=>ei j (by simp [geometryPorts] at use;simp;omega) (by simp [geometryPorts] at use;simp [queryHeaderDst];omega))
    (Complex.ext (er 190410 (by decide)) (er 190411 (by decide)))
  have lim:e.indices 193227=T+1:=limit.trans (congrArg (·+1) ((hi 190302 (by decide)).trans ctx.maxDepth))
  obtain ⟨u,f,op,hf,bill,records,near,lo,up,mem,ix,re⟩:=actual_target_selection e rfl geo zero one lim rad sep
  have inner:=execute_sequence _ _ _ _ _ _ _ dop hd op
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ hop.1 hop.2.1 inner,halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    by change 24+1+(5+1+u)≤_;dsimp only [T];omega,cz ▸ records,near,cz ▸ lo,cz ▸ up,?_,?_,?_⟩
  · intro y bound;exact (mem y (by rwa [cz])).trans (congrFun em y)
  · intro j keep;exact (ix j keep.1).trans (di j keep.2)
  · intro j keep;exact (re j keep.1).trans (er j keep.2)
end NLARootBatch.LocalTarget
end
