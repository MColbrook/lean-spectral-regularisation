module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWriteKeyedGramBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def nextGramColumn(side:Bool):=sequenceProgram (observedGramBlock side) (program (bumpLocal 193241))
def gramColumnKept(side:Bool)(i:ℕ):Prop:=observedGramKept side i ∧ i≠193241 ∧ i≠193156
instance(side:Bool)(i:ℕ):Decidable (gramColumnKept side i):=inferInstanceAs (Decidable (_∧_∧_))
def gramRealKept(i:ℕ):Prop:= (4 : ℕ) ≤ i ∧ i∉[191407,190440,190441,191408,191630,191631,191632]
instance(i:ℕ):Decidable (gramRealKept i):=by unfold gramRealKept;infer_instance
theorem GramBankContext.after_counter {k T q cap raw bit label out atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}{a f:MachineState}
    (v:GramBankContext side x z T q cap raw bit label out atlas axes a)(same:f.memory=a.memory)
    (ix:∀ j,j∉[193240,193241,193156] → f.indices j=a.indices j):GramBankContext side x z T q cap raw bit label out atlas axes f:=by
  refine ⟨v.reader.move (fun j used=>ix j (by cases side <;>simp [axisReaderPorts] at used ⊢ <;>omega))
    (fun y _ _=>congrFun same y),v.model,(ix _ (by decide)).trans v.outPtr,(ix _ (by decide)).trans v.width,
    (ix _ (by cases side <;>decide)).trans v.source,(ix _ (by cases side <;>decide)).trans v.dim,v.room,v.recordsAbove⟩
theorem next_gram_column {k T q cap raw bit label out atlas i j:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(view:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (row:a.indices 193240=i)(col:a.indices 193241=j)(rowFit:i≤(T+1)*1681)(colFit:j≤(T+1)*1681):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f,execute (nextGramColumn side) t a=some f ∧ Halted (nextGramColumn side) f ∧
      t≤localBlockSize G cap i*(37*localBlockSize G cap j+8)+6*T+108+22*Nat.clog 2 (k+1) ∧
      GramBankContext side x z T q cap raw bit label out atlas axes f ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory)
        (fun e=>e.valid G cap ∧ e.groupRow=i ∧ e.groupColumn=j) a f ∧ f.indices 193241=j+1 ∧
      (∀ y,gramColumnKept side y → f.indices y=a.indices y) ∧ ∀ y,gramRealKept y → f.registers y=a.registers y:=by
  intro G D
  obtain ⟨t,b,go,hb,cost,ctx,w,_,bi,br⟩:=write_keyed_block a pc view row col rowFit colFit
  let c:MachineState:={b with pc:=0}
  let g:=run (bumpLocal 193241) c
  have next:=program_correct (bumpLocal 193241) c rfl
  obtain ⟨up,idx⟩:=bump_local (a:=c) 193241 (by decide)
  have mem:g.memory=b.memory:=run_memory _ _
  have reg:g.registers=b.registers:=run_reals _ _
  let f:=relocateState (observedGramBlock side).length g
  have ctx':GramBankContext side x z T q cap raw bit label out atlas axes f:=
    ctx.after_counter (f:=f) mem (fun y ok=>idx y (by simp at ok;tauto) (by simp at ok;tauto))
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hb next.1,halted_sequence _ _ _ next.2.1,by change t+1+2≤_;dsimp only [G];omega,
    ctx',?_,up.trans (congrArg (·+1) ((bi _ (by cases side <;>decide)).trans col)),
    fun y ok=>(idx y ok.2.1 ok.2.2).trans (bi y ok.1),fun y ok=>(congrFun reg y).trans (br y ok.1 ok.2)⟩
  constructor
  · intro e used;change NLAPolynomialDegree.readComplex g.memory _ 0=_
    rw [mem];exact w.done e used
  · intro y avoid;exact (congrFun mem y).trans (w.outside y avoid)
end NLARootBatch.LocalTarget
end
