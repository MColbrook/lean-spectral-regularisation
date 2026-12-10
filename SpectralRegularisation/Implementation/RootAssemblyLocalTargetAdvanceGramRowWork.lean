module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllGramColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def nextGramRowArgs:List Assignment:=[.literal 193241 0,.literal 193156 1,.add 193240 193240 193156]
def nextGramRow(side:Bool):=sequenceProgram (localGramRow side) (program nextGramRowArgs)
def gramRowKept(side:Bool)(j:ℕ):Prop:=gramColumnKept side j ∧ j≠193240
instance(side:Bool)(j:ℕ):Decidable (gramRowKept side j):=inferInstanceAs (Decidable (_∧_))
theorem next_row_arguments(a:MachineState):
    let f:=run nextGramRowArgs a
    f.indices 193240=a.indices 193240+1 ∧ f.indices 193241=0 ∧ (∀ j,j∉[193240,193241,193156] → f.indices j=a.indices j):=by
  intro f
  refine ⟨?_,?_,?_⟩
  · simp [f,nextGramRowArgs,run,applyAssignment,destination,value]
  · simp [f,nextGramRowArgs,run,applyAssignment,destination,value]
  · intro j out;simp at out
    simp [f,nextGramRowArgs,run,applyAssignment,destination,value,Function.update_apply,out.1,out.2.1,out.2.2]
theorem advance_gram_row {k T q cap raw bit label out atlas i:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(view:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (row:a.indices 193240=i)(col:a.indices 193241=0)(count:a.indices 193242=(T+1)*1681+1)(rowFit:i≤(T+1)*1681):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f,execute (nextGramRow side) t a=some f ∧ Halted (nextGramRow side) f ∧
      t≤(∑ j∈Finset.range (G+1),(gramPairFee G cap T k i j+2))+5 ∧
      GramBankContext side x z T q cap raw bit label out atlas axes f ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory)
        (fun e=>e.valid G cap ∧ e.groupRow=i) a f ∧
      f.indices 193240=i+1 ∧ f.indices 193241=0 ∧
      (∀ y,gramRowKept side y → f.indices y=a.indices y) ∧ ∀ y,gramRealKept y → f.registers y=a.registers y:=by
  intro G D
  obtain ⟨u,b,go,hb,bill,ctx,w,ix,re⟩:=scan_gram_row a pc view row col count rowFit
  let c:MachineState:={b with pc:=0}
  let g:=run nextGramRowArgs c
  let f:=relocateState (localGramRow side).length g
  have init:=program_correct nextGramRowArgs c rfl
  obtain ⟨inc,zero,fi⟩:=next_row_arguments c
  have fm:f.memory=b.memory:=run_memory _ _
  have fr:f.registers=b.registers:=run_reals _ _
  have scene:GramBankContext side x z T q cap raw bit label out atlas axes f:=ctx.after_counter (f:=f) fm fi
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hb init.1,halted_sequence _ _ _ init.2.1,
    by change u+1+3≤_;dsimp only [G];omega,scene,Writes.byMemory rfl fm w,
    inc.trans (congrArg (·+1) ((ix _ (by cases side <;>decide)).trans row)),zero,?_,fun y ok=>(congrFun fr y).trans (re y ok)⟩
  intro y ok;have a1:=ok.1.2.1;have a2:=ok.1.2.2;have a3:=ok.2
  exact (fi y (by simp;tauto)).trans (ix y ok.1)
end NLARootBatch.LocalTarget
end

