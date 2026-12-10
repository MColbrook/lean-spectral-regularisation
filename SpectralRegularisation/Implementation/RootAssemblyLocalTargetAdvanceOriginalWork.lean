module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetOriginalRowWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPersistentQueryPortsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def incrementTargetArgs:List Assignment:=[.literal 193259 1,.add 190453 190453 193259]
def nextOriginalTarget(side:Bool):=sequenceProgram (originalQueryRow side) (program incrementTargetArgs)
def traversalIndex(side:Bool)(j:ℕ):Prop:=queryPersistent side j ∧ j∉[193259,190453]
instance(side:Bool)(j:ℕ):Decidable (traversalIndex side j):=inferInstanceAs (Decidable (_∧_))
def traversalReal(j:ℕ):Prop:=selectSourceR j ∧ filledReal j
instance(j:ℕ):Decidable (traversalReal j):=inferInstanceAs (Decidable (_∧_))
theorem advance_original_row {n k r τ M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z (τ+14) M s start frozen C G atlas a)(tgt:Fin n)(counter:a.indices 190453=tgt.val)
    (node:‖z tgt‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀i:Fin k,(if side then star (z tgt) else z tgt)≠x i):
    let T:=τ+14
    let m:=queryWidth T M s
    let pt:=if side then star (z tgt) else z tgt
    ∃t f,execute (nextOriginalTarget side) t a=some f ∧ Halted (nextOriginalTarget side) f ∧ t≤singleTargetPrice T k M s r+3 ∧
      SideQueryContext side x U cf z T M s start frozen C G atlas f ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2*(T+1)+4*((T+1)*1681)+3 ∧
      (∃chosen axes,PublishedTargetWords x U (cf tgt) pt T M s (targetCBase C m tgt.val) (targetGBase G m tgt.val) atlas a.memory chosen axes f.memory) ∧
      (∀y,y<a.indices 31 → (y<targetCBase C m tgt.val ∨ targetCBase C m (tgt.val+1)≤y) →
       (y<targetGBase G m tgt.val ∨ targetGBase G m (tgt.val+1)≤y) → f.memory y=a.memory y) ∧
      f.indices 190453=tgt.val+1 ∧ (∀j,traversalIndex side j → f.indices j=a.indices j) ∧ ∀j,traversalReal j → f.registers j=a.registers j:=by
  intro T m pt
  obtain ⟨u,b,chosen,axes,op,hb,fee,w,lo,hi,mem,ix,re⟩:=original_query_row a pc ctx tgt counter node rad sep apart
  let c:MachineState:={b with pc:=0}
  let d:=run incrementTargetArgs c
  let f:=relocateState (originalQueryRow side).length d
  have hdr:=program_correct incrementTargetArgs c rfl
  have im(j:ℕ)(outside:j∉[193259,190453]):f.indices j=b.indices j:=by
    change (run incrementTargetArgs c).indices j=c.indices j
    simp at outside;simp [incrementTargetArgs,run,applyAssignment,destination,value,Function.update_apply,outside.1,outside.2]
  have rm:f.memory=b.memory:=run_memory _ _
  have rr:f.registers=b.registers:=run_reals _ _
  have fi(j:ℕ)(keep:traversalIndex side j):f.indices j=a.indices j:=(im j keep.2).trans (ix j keep.1.1 keep.1.2)
  have ft:f.indices 31=b.indices 31:=im 31 (by decide)
  have next:SideQueryContext side x U cf z T M s start frozen C G atlas f:=by
    apply ctx.move (f:=f) (ft.symm ▸ lo)
    · intro y small
      have c0:y<C:=small.trans_le ctx.frozenBefore
      have c1:C≤targetCBase C m tgt.val:=by unfold targetCBase;omega
      have cN:C≤targetCBase C m n:=by unfold targetCBase;omega
      have g0:G≤targetGBase G m tgt.val:=by unfold targetGBase;omega
      have cG:C≤G:=cN.trans ctx.ordered
      exact (congrFun rm y).trans (mem y (small.trans_le ctx.hierarchy.present) (Or.inl (c0.trans_le c1)) (Or.inl (c0.trans_le (cG.trans g0))))
    · intro j need
      apply fi j
      refine ⟨query_port_frames side j need,?_⟩
      cases side <;>simp [allQueryPorts,sourceGeometryPorts,allSourcePorts,queryBankPorts,lowSlotBase,targetCoefficientsPort,targetGramPort,atlasBasePort,atlasStridePort] at need <;>simp <;>omega
  have inc:f.indices 190453=b.indices 190453+1:=by
    change (run incrementTargetArgs c).indices 190453=c.indices 190453+1
    simp [incrementTargetArgs,run,applyAssignment,destination,value,Function.update_apply]
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ op hb hdr.1,halted_sequence _ _ _ hdr.2.1,by change u+1+2≤_;dsimp only [T];omega,next,
    ft.symm ▸ lo,ft.symm ▸ hi,⟨chosen,axes,by rw [rm];exact w⟩,fun y s0 s1 s2=>(congrFun rm y).trans (mem y s0 s1 s2),
    inc.trans (congrArg (·+1) ((ix 190453 (by decide) (by cases side <;>decide)).trans counter)),fi,
    fun j ok=>(congrFun rr j).trans (re j ok.1 ok.2)⟩
end NLARootBatch.LocalTarget
end
