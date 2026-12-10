module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedGramBlockWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMatrixFootprintWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
def modelBlock(out G cap atlas dim:ℕ)(axes:ℕ→Axis)(i j:ℕ):Block:=axisBlock out (G*cap+1) atlas dim (axes i) (axes j)
def modelWord(out G cap atlas dim:ℕ)(axes:ℕ→Axis)(mem:ℕ→ℝ)(e:LocalEntry):ℂ:=
  (modelBlock out G cap atlas dim axes e.groupRow e.groupColumn).entry mem e.row e.col
structure GramBankContext {k:ℕ}(side:Bool)(x:Fin k→ℂ)(z:ℂ)(T q cap raw bit label out atlas:ℕ)(axes:ℕ→Axis)
    (a:MachineState):Prop where
  reader:AxisReader side x z T q cap raw bit label a
  model:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes
  outPtr:a.indices 193140=out
  width:a.indices 193141=((T+1)*1681)*cap+1
  source:a.indices (atlasBasePort side)=atlas
  dim:a.indices (atlasStridePort side)=(T+1)*k*q+k+1
  room:atlas+2*((T+1)*k*q+k+1)^2≤out
  recordsAbove:out+2*(((T+1)*1681)*cap+1)^2≤raw
theorem GramBankContext.live {k T q cap raw bit label out atlas i j:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}{a:MachineState}
    (v:GramBankContext side x z T q cap raw bit label out atlas axes a)(rowFit:i≤(T+1)*1681)(colFit:j≤(T+1)*1681):
    (modelBlock out ((T+1)*1681) cap atlas ((T+1)*k*q+k+1) axes i j).Live:=by
  let G:=(T+1)*1681
  have fit:(axes j).offset+(axes j).count≤G*cap+1:=by
    rw [v.model.starts j colFit,v.model.sizes j colFit]
    by_cases last:j=G
    · subst j;simp [G,localBlockStart,localBlockSize]
    · have bound:j<G:=by change j≤G at colFit;omega
      have sized:localBlockSize ((T+1)*1681) cap j=cap:=by change (if j=G then 1 else cap)=cap;rw [if_neg last]
      have le:=Nat.mul_le_mul_right cap bound;rw [Nat.succ_mul] at le
      rw [sized];unfold localBlockStart;omega
  exact ⟨by simpa only [pow_two,modelBlock,axisBlock] using v.room,v.model.live i rowFit,v.model.live j colFit,fit⟩
theorem GramBankContext.transfer {k T q cap raw bit label out atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}{a f:MachineState}
    (v:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (ix:∀ j,observedGramKept side j → f.indices j=a.indices j)
    (mem:∀ y,raw≤y → y<raw+4*((T+1)*1681) → f.memory y=a.memory y):
    GramBankContext side x z T q cap raw bit label out atlas axes f:=by
  have rr:AxisReader side x z T q cap raw bit label f:=v.reader.move (fun j use=>ix j
    ⟨⟨reader_ports_kept side false j use,reader_ports_kept side true j use⟩,by
      cases side <;>simp only [axisReaderPorts,List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,ite_false,ite_true] at use <;>
      rcases use with h|h|h|h|h|h|h|h|h <;>subst j <;>decide⟩) mem
  exact ⟨rr,v.model,(ix _ (by cases side <;>decide)).trans v.outPtr,(ix _ (by cases side <;>decide)).trans v.width,
    (ix _ (by cases side <;>decide)).trans v.source,(ix _ (by cases side <;>decide)).trans v.dim,v.room,v.recordsAbove⟩
theorem model_address {k T q cap bit label:ℕ}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (model:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes)(out atlas dim:ℕ)(e:LocalEntry)
    (v:e.valid ((T+1)*1681) cap):
    (modelBlock out ((T+1)*1681) cap atlas dim axes e.groupRow e.groupColumn).address e.row e.col=localWord out ((T+1)*1681) cap e:=by
  simp [modelBlock,axisBlock,Block.address,localWord,localCoordinate,model.starts e.groupRow v.1,model.starts e.groupColumn v.2.1,localBlockStart]
end NLARootBatch.LocalTarget
end
