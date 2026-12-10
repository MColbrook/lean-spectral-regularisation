module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
def blockKept (i : ℕ) : Prop := stableRead i ∧ i ≠ 193152
instance (i : ℕ) : Decidable (blockKept i) := inferInstanceAs (Decidable (_ ∧ _))
theorem block_from_kept (side:Bool) {a f:MachineState} (keep:∀ i,blockKept i → f.indices i=a.indices i):
    blockAt side f=blockAt side a:=by
  cases side <;> simp only [blockAt,atlasBasePort,atlasStridePort,Bool.false_eq_true,ite_false,ite_true,Block.mk.injEq]
  all_goals exact ⟨keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩
def zeroLocal (i:ℕ) : List Assignment := [.literal i 0]
theorem zero_local (i:ℕ)(a:MachineState): (run (zeroLocal i) a).indices i=0 ∧
     ∀ k,k≠i → (run (zeroLocal i) a).indices k=a.indices k:=by
  constructor
  · simp [zeroLocal,run,applyAssignment,destination,value]
  · intro k h; simp [zeroLocal,run,applyAssignment,destination,value,Function.update_apply,h]
def rowFromZero (side:Bool):=sequenceProgram (program (zeroLocal 193153)) (localRow side)
def advanceLocalRow (side:Bool):=sequenceProgram (rowFromZero side) (program (bumpLocal 193152))
theorem advance_local_row (side:Bool)(a:MachineState)(pc:a.pc=0)(b:Block)(layout:blockAt side a=b)
    (live:b.Live)(i:ℕ)(atRow:a.indices 193152=i):
    ∃ t f, execute (advanceLocalRow side) t a=some f ∧ Halted (advanceLocalRow side) f ∧ t≤37*b.cols+6 ∧
      Writes (b.address i) (b.entry a.memory i) (fun j=>j<b.cols) a f ∧ f.indices 193152=i+1 ∧
      (∀ k,blockKept k → f.indices k=a.indices k) ∧ ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k:=by
  let e:=run (zeroLocal 193153) a
  have init:=program_correct (zeroLocal 193153) a pc
  obtain ⟨zero,others⟩:=zero_local 193153 a
  let c:MachineState:={e with pc:=0}
  have lay:blockAt side c=b:=(block_from_stable side (fun k hk=>others k hk.2)).trans layout
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,ex,hf,bill,write,endCol,idx,regs⟩:=run_local_row side c rfl b lay live i
    ((others 193152 (by decide)).trans atRow) zero
  let g:MachineState:={f with pc:=0}
  have move:=program_correct (bumpLocal 193152) g rfl
  obtain ⟨inc,other⟩:=bump_local (a:=g) 193152 (by decide)
  let z:=run (bumpLocal 193152) g
  have zm:z.memory=f.memory:=run_memory _ _
  have first:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ex
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first (halted_sequence _ _ _ hf) move.1,
    halted_sequence _ _ _ move.2.1,?_,?_,?_,?_,?_⟩
  · change 1+1+t+1+2≤37*b.cols+6;omega
  · rw [cm] at write
    exact ⟨fun j hj=>by change NLAPolynomialDegree.readComplex z.memory _ 0=_;rw [zm];exact write.done j hj,
      fun x hx=>(congrFun zm x).trans ((write.outside x hx).trans (congrFun cm x))⟩
  · change z.indices 193152=i+1
    exact inc.trans (congrArg (·+1) ((idx _ (by decide)).trans ((others _ (by decide)).trans atRow)))
  · intro k keep
    exact (other k keep.2 (fun eq=>by subst k;exact (show ¬blockKept 193156 by decide) keep)).trans
      ((idx k keep.1).trans (others k keep.1.2))
  · intro k safe
    exact (congrFun (run_reals (bumpLocal 193152) g) k).trans ((regs k safe).trans
      (congrFun (run_reals (zeroLocal 193153) a) k))
end NLARootBatch.LocalTarget
end
