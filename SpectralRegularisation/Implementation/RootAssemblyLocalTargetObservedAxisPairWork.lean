module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedAxisReaderWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEquivalentBlocksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def pairLocalAxes(side:Bool):=sequenceProgram (observedAxisProgram side false 193240) (observedAxisProgram side true 193241)
def pairAxesKept(side:Bool)(i:ℕ):Prop:=observedAxisKept side false i ∧ observedAxisKept side true i
instance(side:Bool)(i:ℕ):Decidable (pairAxesKept side i):=inferInstanceAs (Decidable (_ ∧ _))
theorem reader_ports_kept (side col:Bool)(j:ℕ)(use:j∈axisReaderPorts side):observedAxisKept side col j:=by
  cases side <;>simp only [axisReaderPorts,List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,ite_false,ite_true] at use <;>
    rcases use with h|h|h|h|h|h|h|h|h <;>subst j <;>cases col <;>decide
theorem row_axis_fixed (side:Bool)(a f:MachineState)(idx:∀ j,observedAxisKept side true j → f.indices j=a.indices j):
    axisAt false f=axisAt false a:=by
  unfold axisAt
  have eq (j:ℕ)(hit:j∈[193142,193144,193146,193148,193150]):f.indices j=a.indices j:=by
    apply idx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hit;rcases hit with h|h|h|h|h <;>subst j <;>cases side <;>decide
  simp only [axisBase,Bool.false_eq_true,ite_false,eq _ (by decide : 193142∈[193142,193144,193146,193148,193150]),
    eq _ (by decide : 193144∈[193142,193144,193146,193148,193150]),eq _ (by decide : 193146∈[193142,193144,193146,193148,193150]),
    eq _ (by decide : 193148∈[193142,193144,193146,193148,193150]),eq _ (by decide : 193150∈[193142,193144,193146,193148,193150])]
theorem read_axis_pair {k T q cap raw bit label i j:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(reader:AxisReader side x z T q cap raw bit label a)
    (model:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes)
    (row:a.indices 193240=i)(col:a.indices 193241=j)(rowFit:i≤(T+1)*1681)(colFit:j≤(T+1)*1681):
    ∃ t f,execute (pairLocalAxes side) t a=some f ∧ Halted (pairLocalAxes side) f ∧
      t≤6*T+101+22*Nat.clog 2 (k+1) ∧ AxisEquivalent (axisAt false f) (axes i) ∧
      AxisEquivalent (axisAt true f) (axes j) ∧ f.memory=a.memory ∧
      (∀ v,pairAxesKept side v → f.indices v=a.indices v) ∧
      ∀ u,4≤u → u∉[191407,190440,190441,191408] → f.registers u=a.registers u:=by
  obtain ⟨u,b,go,hb,cu,first,bm,bi,br⟩:=read_observed_axis false 193240 a pc (by decide) reader model row rowFit
  let c:MachineState:={b with pc:=0}
  have rd:AxisReader side x z T q cap raw bit label c:=reader.move (f:=c) (fun v ok=>bi v (reader_ports_kept side false v ok))
    (fun y _ _=>congrFun bm y)
  obtain ⟨v,f,run,hf,cv,second,fm,fi,fr⟩:=read_observed_axis true 193241 c rfl (by decide) rd model
    ((bi _ (by cases side <;>decide)).trans col) colFit
  have rowFixed:=row_axis_fixed side c f fi
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ hf,by change u+1+v≤_;omega,
    ?_,second,fm.trans bm,fun v ok=>(fi v ok.2).trans (bi v ok.1),fun v lo ok=>(fr v lo ok).trans (br v lo ok)⟩
  change AxisEquivalent (axisAt false f) (axes i)
  rw [rowFixed];exact first
end NLARootBatch.LocalTarget
end
