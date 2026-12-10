module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSelectedRowLayoutWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideQueryContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def selectSourceRow(side:Bool):=sequenceProgram (singleTargetPath side) (queryAndSearch side)
def selectSourceI(j:ℕ):Prop:=j∉axisUsed ∧ (j<193210 ∨ 193215<j) ∧ searchTailI j ∧ j∉queryHeaderDst
instance(j:ℕ):Decidable (selectSourceI j):=inferInstanceAs (Decidable (_∧_∧_∧_))
def selectSourceR(j:ℕ):Prop:=(j<190300 ∨ 190321<j) ∧ j∉[190300,190320,193213,190410,190411] ∧ searchTailR j
instance(j:ℕ):Decidable (selectSourceR j):=inferInstanceAs (Decidable (_∧_∧_))
theorem select_source_row {n k r τ M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z (τ+14) M s start frozen C G atlas a)(tgt:Fin n)(counter:a.indices 190453=tgt.val)
    (node:‖z tgt‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖):
    let T:=τ+14
    let pt:=if side then star (z tgt) else z tgt
    let raw:=a.indices 31+2*(T+1)
    let m:=queryWidth T M s
    ∃ t b,execute (selectSourceRow side) t a=some b ∧ Halted (selectSourceRow side) b ∧
      t≤28*(T+1)+44+(T+1)*(1681*(27*Nat.clog 2 (k+1)+202)+16)+1681*(16*Nat.clog 2 (k+1)+66)+126+11*Nat.clog 2 (k+1) ∧
      SelectedLayout side k r T M s (targetCBase C m tgt.val) (targetGBase G m tgt.val) raw atlas b ∧
      NearSource side x U (cf tgt) (z tgt) tgt frozen b ∧ TargetRecordsAt x pt T raw (T+1) b ∧ NearChoice x pt T b ∧
      raw+4*((T+1)*1681)≤b.indices 31 ∧ b.indices 31≤raw+4*((T+1)*1681)+1 ∧
      (∀y,y<a.indices 31 → b.memory y=a.memory y) ∧
      (∀j,selectSourceI j → b.indices j=a.indices j) ∧ ∀j,selectSourceR j → b.registers j=a.registers j:=by
  intro T pt raw m
  have source:=ctx.sources.atTarget tgt counter
  obtain ⟨u,p,op,hp,bill,front,_,scene,pathMem,pathI,pathR⟩:=true_target_path side (z tgt) a pc ctx.hierarchy (counter.symm ▸ source.zword) node
  let d:MachineState:={p with pc:=0}
  have dp:d.indices 31=raw:=front
  have di(j:ℕ)(left:j∉axisUsed)(right:j<193210 ∨ 193215<j):d.indices j=a.indices j:=pathI j left right
  have sc:TargetScanGeometry x pt T start (a.indices 31+2*(T+1)) d:=scene.transport scene.present (fun _ _=>rfl) (fun _ _=>rfl) rfl
  obtain ⟨v,b,run,hb,fee,records,near,lo,hi,mem,ix,re⟩:=prepare_and_search side d rfl sc rad sep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,keep⟩:=query_header_args side d
  have endI(j:ℕ)(ok:selectSourceI j):b.indices j=a.indices j:=(ix j ok.2.2.1).trans ((keep j ok.2.2.2).trans (di j ok.1 ok.2.1))
  have rm(y:ℕ)(low:y<a.indices 31):b.memory y=a.memory y:=(mem y (by rw [dp];dsimp only [raw];omega)).trans (pathMem y (Or.inl low))
  have moved:NearSource side x U (cf tgt) (z tgt) tgt frozen b:=source.move (fun j member=>endI j (by
    cases side <;>simp [nearPorts,lowSlotBase] at member <;>rcases member with h|h|h|h|h|h|h <;>subst j <;>decide))
    (fun y low=>rm y (low.trans_le ctx.hierarchy.present))
  have rankPort:a.indices (if side then 187440 else 187430)=r:=by cases side <;>exact ctx.sources.rank
  have lay:=selected_layout_from_header side d b ix ((di _ (by decide) (by decide)).trans ctx.hierarchy.dimension)
    ((di _ (by cases side <;>decide) (by cases side <;>decide)).trans rankPort) ((di _ (by decide) (by decide)).trans ctx.hierarchy.maxDepth)
    ((di _ (by decide) (by decide)).trans ctx.expansion) ((di _ (by decide) (by decide)).trans ctx.maximum)
    ((di _ (by decide) (by decide)).trans ctx.width) ((di _ (by cases side <;>decide) (by cases side <;>decide)).trans ctx.origin)
    ((di _ (by cases side <;>decide) (by cases side <;>decide)).trans ctx.stride)
    ((di _ (by cases side <;>decide) (by cases side <;>decide)).trans ctx.count)
  dsimp only at lay
  have dC: d.indices (targetCoefficientsPort side)=C:=(di _ (by cases side <;>decide) (by cases side <;>decide)).trans ctx.coefficient
  have dG: d.indices (targetGramPort side)=G:=(di _ (by cases side <;>decide) (by cases side <;>decide)).trans ctx.gram
  have dm:d.indices 187500=m:=(di _ (by decide) (by decide)).trans ctx.width
  have dt:d.indices 190453=tgt.val:=(di _ (by decide) (by decide)).trans counter
  rw [dp,dC,dG,dt,dm] at lay
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ op hp run,halted_sequence _ _ _ hb,by dsimp only [T];omega,
    by rcases lay with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩;exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩,
    moved.move (fun _ _=>rfl) (fun _ _=>rfl),dp ▸ records,near,dp ▸ lo,dp ▸ hi,rm,endI,?_⟩
  intro j safe;exact (re j safe.2.2).trans (pathR j safe.1 safe.2.1)
end NLARootBatch.LocalTarget
end
