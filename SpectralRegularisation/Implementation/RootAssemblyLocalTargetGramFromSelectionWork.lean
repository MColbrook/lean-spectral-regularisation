module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetActualGramPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
theorem gram_from_selection {k T q cap raw out atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}
    (a:MachineState)(pc:a.pc=0)
    (rec:TargetRecordsAt x z T raw (T+1) a)(choice:NearChoice x z T a)
    (dim:a.indices 193173=k)(prec:a.indices 193174=q)(pad:a.indices 193175=cap)
    (total:a.indices 193225=(T+1)*1681)(base:a.indices 191400=raw)(depth:a.indices 190302=T)
    (atlasSize:a.indices (if side then 192135 else 192132)=(T+1)*k*q)
    (dst:a.indices 193140=out)(width:a.indices 193141=(T+1)*1681*cap+1)
    (ap:a.indices (atlasBasePort side)=atlas)(size:a.indices (atlasStridePort side)=(T+1)*k*q+k+1)
    (fit:atlas+2*((T+1)*k*q+k+1)^2≤out)(allocated:out+2*((T+1)*1681*cap+1)^2≤raw)
    (row:a.indices 193240=0)(col:a.indices 193241=0)(count:a.indices 193242=(T+1)*1681+1):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f axes, execute (allTargetGram side) t a=some f ∧ Halted (allTargetGram side) f ∧
      t≤allGramFee G cap T k ∧ TargetAxisData x z T q cap ((T+1)*k*q) (a.indices 190565) (a.indices 190566) axes ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory) (fun e=>e.valid G cap) a f ∧
      TargetRecordsAt x z T raw (T+1) f ∧ NearChoice x z T f ∧
      (∀ y,y<out ∨ out+2*(G*cap+1)^2≤y → f.memory y=a.memory y) ∧
      (∀ u,gramRowKept side u → f.indices u=a.indices u) ∧ ∀ u,gramRealKept u → f.registers u=a.registers u:=by
  intro G D
  obtain ⟨axes,model⟩:=axes_of_received_records (q:=q) (cap:=cap) rec choice
  let rd:AxisReader side x z T q cap raw (a.indices 190565) (a.indices 190566) a:=
    ⟨dim,prec,pad,total,base,rfl,rfl,depth,atlasSize,rec⟩
  have ctx:GramBankContext side x z T q cap raw (a.indices 190565) (a.indices 190566) out atlas axes a:=
    ⟨rd,model,dst,width,ap,size,fit,allocated⟩
  obtain ⟨t,f,run,hf,bill,ctx',words,mem,ix,re⟩:=all_target_gram a pc ctx row col count
  have sameChoice:NearChoice x z T f:=by
    unfold NearChoice
    rw [ctx'.reader.accepted,ctx'.reader.selected]
    exact choice
  exact ⟨t,f,axes,run,hf,bill,model,words,ctx'.reader.records,sameChoice,mem,ix,re⟩
end NLARootBatch.LocalTarget
end
