module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetOriginalSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def zeroTargetArgs:List Assignment:=[.literal 190453 0]
def scanAllTargets(side:Bool):=sequenceProgram (program zeroTargetArgs) (originalTargetSweep side)
theorem reset_and_sweep {n k r τ M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z (τ+14) M s start frozen C G atlas a)
    (nodes:∀i,‖z i‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀(j:Fin n)(i:Fin k),(if side then star (z j) else z j)≠x i):
    let T:=τ+14
    let m:=queryWidth T M s
    let growth:=2*(T+1)+4*((T+1)*1681)+3
    ∃t f,execute (scanAllTargets side) t a=some f ∧ Halted (scanAllTargets side) f ∧
      t≤n*(singleTargetPrice T k M s r+5)+3 ∧ SideQueryContext side x U cf z T M s start frozen C G atlas f ∧
      (∀i:Fin n,∃chosen axes,PublishedTargetWords x U (cf i) (if side then star (z i) else z i) T M s
        (targetCBase C m i.val) (targetGBase G m i.val) atlas a.memory chosen axes f.memory) ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+n*growth ∧
      (∀y,y<a.indices 31 → (y<C ∨ targetCBase C m n≤y) → (y<G ∨ targetGBase G m n≤y) → f.memory y=a.memory y) ∧
      (∀j,traversalIndex side j → f.indices j=a.indices j) ∧ ∀j,traversalReal j → f.registers j=a.registers j:=by
  intro T m growth
  have hdr:=program_correct zeroTargetArgs a pc
  have zero:(run zeroTargetArgs a).indices 190453=0:=by simp [zeroTargetArgs,run,applyAssignment,destination,value]
  have im(j:ℕ)(h:j≠190453):(run zeroTargetArgs a).indices j=a.indices j:=by
    simp [zeroTargetArgs,run,applyAssignment,Function.update_apply,destination,value,h]
  have mem:=run_memory zeroTargetArgs a
  have reg:=run_reals zeroTargetArgs a
  generalize hd:run zeroTargetArgs a=b at hdr zero im mem reg
  let c:MachineState:={b with pc:=0}
  have ctop:c.indices 31=a.indices 31:=im 31 (by decide)
  have memory:c.memory=a.memory:=mem
  have sc:SideQueryContext side x U cf z T M s start frozen C G atlas c:=ctx.move (f:=c) ctop.ge
    (fun j _=>congrFun memory j) (fun j member=>im j (by
      cases side <;>simp [allQueryPorts,sourceGeometryPorts,allSourcePorts,queryBankPorts,lowSlotBase,targetCoefficientsPort,targetGramPort,atlasBasePort,atlasStridePort] at member <;>omega))
  obtain ⟨v,f,op,hf,bill,done,ix,re⟩:=original_target_sweep c rfl sc zero nodes rad sep apart
  let g:=relocateState (program zeroTargetArgs).length f
  have live:SideQueryContext side x U cf z T M s start frozen C G atlas g:=done.ctx.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨_,g,execute_sequence _ _ _ _ _ _ _ hdr.1 hdr.2.1 op,halted_sequence _ _ _ hf,by change 1+1+v≤_;dsimp only [T];omega,live,
    ?_,ctop ▸ done.increasing,ctop ▸ done.frontier,?_,?_,fun j ok=>(re j ok).trans (congrFun reg j)⟩
  · intro i
    obtain ⟨chosen,axes,words⟩:=done.written i i.isLt
    exact ⟨chosen,axes,by rw [←memory];exact words⟩
  · intro y low oc og;exact (done.priorMemory y (ctop.symm ▸ low) oc og).trans (congrFun mem y)
  · intro j ok;exact (ix j ok).trans (im j (by have h:=ok.2;simp at h;tauto))
end NLARootBatch.LocalTarget
end
