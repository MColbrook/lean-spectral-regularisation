module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedAxisPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def observedGramBlock(side:Bool):=sequenceProgram (pairLocalAxes side) (localBlock side)
def observedGramKept(side:Bool)(i:ℕ):Prop:=pairAxesKept side i ∧ blockKept i
instance(side:Bool)(i:ℕ):Decidable (observedGramKept side i):=inferInstanceAs (Decidable (_∧_))
theorem execute_observed_gram_block {k T q cap raw bit label i j:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(reader:AxisReader side x z T q cap raw bit label a)
    (model:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes)
    (row:a.indices 193240=i)(col:a.indices 193241=j)(rowFit:i≤(T+1)*1681)(colFit:j≤(T+1)*1681)
    (safety:(axisBlock (a.indices 193140) (a.indices 193141) (a.indices (atlasBasePort side)) (a.indices (atlasStridePort side))
      (axes i) (axes j)).Live):
    let b:=axisBlock (a.indices 193140) (a.indices 193141) (a.indices (atlasBasePort side)) (a.indices (atlasStridePort side))
      (axes i) (axes j)
    ∃ t f,execute (observedGramBlock side) t a=some f ∧ Halted (observedGramBlock side) f ∧
      t≤b.rows*(37*b.cols+8)+6*T+105+22*Nat.clog 2 (k+1) ∧
      Writes (fun ij:ℕ×ℕ=>b.address ij.1 ij.2) (fun ij=>b.entry a.memory ij.1 ij.2)
        (fun ij=>ij.2<b.cols ∧ ij.1<b.rows) a f ∧
      (∀ v,observedGramKept side v → f.indices v=a.indices v) ∧
      ∀ v,4≤v → v∉[191407,190440,190441,191408,191630,191631,191632] → f.registers v=a.registers v:=by
  intro b
  obtain ⟨t,p,op,hp,price,rows,cols,old,pi,pr⟩:=read_axis_pair a pc reader model row col rowFit colFit
  let c:MachineState:={p with pc:=0}
  let zblock:=axisBlock (a.indices 193140) (a.indices 193141) (a.indices (atlasBasePort side)) (a.indices (atlasStridePort side))
    (axisAt false p) (axisAt true p)
  have lay:blockAt side c=zblock:=by
    rw [physical_axis_block]
    change axisBlock (p.indices 193140) (p.indices 193141) (p.indices (atlasBasePort side)) (p.indices (atlasStridePort side)) _ _=_
    rw [pi _ (by cases side <;>decide),pi _ (by cases side <;>decide),
      pi (atlasBasePort side) (by cases side <;>decide),pi (atlasStridePort side) (by cases side <;>decide)]
    rfl
  have live:zblock.Live:=rows.block_live cols safety
  obtain ⟨u,f,run,hf,bill,w,_,fi,fr⟩:=materialize_local_block side c rfl zblock lay live
  have rowEq:zblock.rows=b.rows:=rows.count
  have colEq:zblock.cols=b.cols:=cols.count
  rw [rowEq,colEq] at bill
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ op hp run,halted_sequence _ _ _ hf,by change t+1+u≤_;omega,
    ?_,fun v ok=>(fi v ok.2).trans (pi v ok.1),?_⟩
  · constructor
    · intro ij hit
      have used:ij.2<zblock.cols ∧ ij.1<zblock.rows:=by rwa [rowEq,colEq]
      have word:=w.done ij used
      have dest:zblock.address ij.1 ij.2=b.address ij.1 ij.2:=rows.block_address cols _ _ _ _ _ _
      have val:zblock.entry c.memory ij.1 ij.2=b.entry c.memory ij.1 ij.2:=rows.block_value cols _ _ _ _ _ _ _
      change NLAPolynomialDegree.readComplex f.memory (b.address ij.1 ij.2) 0=b.entry a.memory ij.1 ij.2
      rw [←dest,word,val,show c.memory=a.memory from old]
    · intro y skip
      change f.memory y=a.memory y
      apply (w.outside y ?_).trans (congrFun old y)
      intro ij used;have eq:zblock.address ij.1 ij.2=b.address ij.1 ij.2:=rows.block_address cols _ _ _ _ _ _
      rw [eq];exact skip ij (by rwa [←rowEq,←colEq])
  · intro v lo skip;apply (fr v ?_).trans (pr v lo ?_) <;>simp at skip ⊢ <;>tauto
end NLARootBatch.LocalTarget
end
