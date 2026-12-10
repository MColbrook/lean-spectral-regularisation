module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedAxesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLANaturalIndexCode NLABalancedRecoveryStageSequence
def axisReaderPorts(side:Bool):List ℕ:=[193173,193174,193175,193225,191400,190565,190566,190302,if side then 192135 else 192132]
structure AxisReader {k:ℕ}(side:Bool)(x:Fin k→ℂ)(z:ℂ)(T q cap raw bit label:ℕ)(a:MachineState):Prop where
  dim:a.indices 193173=k
  precision:a.indices 193174=q
  padded:a.indices 193175=cap
  total:a.indices 193225=(T+1)*1681
  source:a.indices 191400=raw
  accepted:a.indices 190565=bit
  selected:a.indices 190566=label
  depth:a.indices 190302=T
  size:a.indices (if side then 192135 else 192132)=(T+1)*k*q
  records:TargetRecordsAt x z T raw (T+1) a
theorem AxisReader.move {k T q cap raw bit label:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{a f:MachineState}
    (v:AxisReader side x z T q cap raw bit label a)(idx:∀ i,i∈axisReaderPorts side → f.indices i=a.indices i)
    (mem:∀ y,raw≤y → y<raw+4*((T+1)*1681) → f.memory y=a.memory y):AxisReader side x z T q cap raw bit label f:=by
  refine ⟨(idx _ (by cases side <;>decide)).trans v.dim,(idx _ (by cases side <;>decide)).trans v.precision,
    (idx _ (by cases side <;>decide)).trans v.padded,(idx _ (by cases side <;>decide)).trans v.total,
    (idx _ (by cases side <;>decide)).trans v.source,(idx _ (by cases side <;>decide)).trans v.accepted,
    (idx _ (by cases side <;>decide)).trans v.selected,(idx _ (by cases side <;>decide)).trans v.depth,
    (idx _ (by cases side <;>decide)).trans v.size,?_⟩
  intro h lt j bound
  apply (v.records h lt j bound).copy
  intro y low high
  have capj:j<1681:=by rwa [(list_stencil 20).2.2] at bound
  exact mem y (by omega) (by omega)
def selectAxisArgs (port:ℕ):List Assignment:=[.literal 193239 0,.add 191401 port 193239]
def observedAxisProgram(side column:Bool)(port:ℕ):=sequenceProgram (program (selectAxisArgs port)) (localAxisCode side column)
def observedAxisKept(side column:Bool)(j:ℕ):Prop:=localAxisKept side column j ∧ j≠191401 ∧ j≠193239
instance(side column:Bool)(j:ℕ):Decidable (observedAxisKept side column j):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem read_observed_axis {k T q cap raw bit label pos:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (column:Bool)(port:ℕ)(a:MachineState)(pc:a.pc=0)(safe:port≠193239)
    (reader:AxisReader side x z T q cap raw bit label a)(model:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes)
    (value:a.indices port=pos)(bound:pos≤(T+1)*1681):
    ∃ t f,execute (observedAxisProgram side column port) t a=some f ∧ Halted (observedAxisProgram side column port) f ∧
      t≤3*T+50+11*Nat.clog 2 (k+1) ∧ AxisEquivalent (axisAt column f) (axes pos) ∧
      f.memory=a.memory ∧ (∀ j,observedAxisKept side column j → f.indices j=a.indices j) ∧
      ∀ j,4≤j → j∉[191407,190440,190441,191408] → f.registers j=a.registers j:=by
  have beginRead:=program_correct (selectAxisArgs port) a pc
  let c:MachineState:={run (selectAxisArgs port) a with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  have sel:c.indices 191401=pos:=by simp [c,selectAxisArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,Function.update_apply,safe,value]
  have ci(i:ℕ)(out:i≠191401)(other:i≠193239):c.indices i=a.indices i:=by
    simp [c,selectAxisArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,Function.update_apply,out,other]
  generalize hdr:c=d at sel ci cm cr
  have dp:d.pc=0:=by rw [←hdr]
  have rd:AxisReader side x z T q cap raw bit label d:=reader.move (fun i member=>ci i (by cases side <;>simp [axisReaderPorts] at member <;>omega)
    (by cases side <;>simp [axisReaderPorts] at member <;>omega)) (fun i _ _=>congrFun cm i)
  obtain ⟨u,f,ex,hf,cost,axis,mem,ix,re⟩:=read_local_axis side column x z (groupKey (k:=k) z) axes d dp rd.dim rd.total
    (sel ▸ bound) (fun j lo=>Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr lo))
    (by intro j lo;rw [rd.source];exact target_stored_group rd.records j lo)
    (by rw [rd.precision,rd.padded];exact model.models)
    (by rw [rd.padded,rd.accepted,rd.size,rd.selected,rd.depth];exact model.final)
  rw [←hdr] at ex
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ beginRead.1 beginRead.2.1 ex,halted_sequence _ _ _ hf,
    by change 2+1+u≤_;omega,by rw [sel] at axis;exact axis,mem.trans cm,
    fun j ok=>(ix j ok.1).trans (ci j ok.2.1 ok.2.2),fun j lo ok=>(re j lo ok).trans (congrFun cr j)⟩
end NLARootBatch.LocalTarget
end
