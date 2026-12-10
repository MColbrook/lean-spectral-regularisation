module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllSourceRowsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideRowIntervalsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def queryBankPorts(side:Bool):List ℕ:=[187515,190379,191410,187500,targetCoefficientsPort side,targetGramPort side,
  atlasBasePort side,atlasStridePort side,if side then 192135 else 192132]
def allQueryPorts(side:Bool):List ℕ:=sourceGeometryPorts++allSourcePorts side++queryBankPorts side
structure SideQueryContext {n k r:ℕ}(side:Bool)(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin n→Fin r→ℂ)(z:Fin n→ℂ)
    (T M s start frozen C G atlas:ℕ)(a:MachineState):Prop where
  hierarchy:QuerySource x T start frozen a
  sources:AllTargetSource side x U cf z frozen a
  frozenBefore:frozen≤C
  atlasBefore:atlas+2*((T+1)*k*(r*s)+k+1)^2≤C
  ordered:targetCBase C (queryWidth T M s) n≤G
  allocated:targetGBase G (queryWidth T M s) n≤a.indices 31
  order:a.indices 187515=n
  expansion:a.indices 190379=s
  maximum:a.indices 191410=M
  width:a.indices 187500=queryWidth T M s
  coefficient:a.indices (targetCoefficientsPort side)=C
  gram:a.indices (targetGramPort side)=G
  origin:a.indices (atlasBasePort side)=atlas
  stride:a.indices (atlasStridePort side)=(T+1)*k*(r*s)+k+1
  count:a.indices (if side then 192135 else 192132)=(T+1)*k*(r*s)
theorem SideQueryContext.move {n k r T M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}{a f:MachineState}(c:SideQueryContext side x U cf z T M s start frozen C G atlas a)
    (top:a.indices 31≤f.indices 31)(mem:∀y,y<frozen → f.memory y=a.memory y)
    (ix:∀j,j∈allQueryPorts side → f.indices j=a.indices j):
    SideQueryContext side x U cf z T M s start frozen C G atlas f:=by
  have i1(j:ℕ)(h:j∈sourceGeometryPorts):f.indices j=a.indices j:=ix j (by simp [allQueryPorts,h])
  have i2(j:ℕ)(h:j∈allSourcePorts side):f.indices j=a.indices j:=ix j (by simp [allQueryPorts,h])
  have i3(j:ℕ)(h:j∈queryBankPorts side):f.indices j=a.indices j:=ix j (by simp [allQueryPorts,h])
  refine ⟨c.hierarchy.move (c.hierarchy.present.trans top) mem i1,c.sources.move i2 mem,c.frozenBefore,c.atlasBefore,c.ordered,
    c.allocated.trans top,(i3 _ (by cases side <;>decide)).trans c.order,(i3 _ (by cases side <;>decide)).trans c.expansion,
    (i3 _ (by cases side <;>decide)).trans c.maximum,(i3 _ (by cases side <;>decide)).trans c.width,
    (i3 _ (by cases side <;>decide)).trans c.coefficient,(i3 _ (by cases side <;>decide)).trans c.gram,
    (i3 _ (by cases side <;>decide)).trans c.origin,(i3 _ (by cases side <;>decide)).trans c.stride,
    (i3 _ (by cases side <;>decide)).trans c.count⟩
end NLARootBatch.LocalTarget
end
