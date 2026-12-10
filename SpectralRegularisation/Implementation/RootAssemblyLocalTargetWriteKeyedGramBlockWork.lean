module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGramContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
theorem write_keyed_block {k T q cap raw bit label out atlas i j:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(v:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (row:a.indices 193240=i)(col:a.indices 193241=j)(rowFit:i≤(T+1)*1681)(colFit:j≤(T+1)*1681):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f,execute (observedGramBlock side) t a=some f ∧ Halted (observedGramBlock side) f ∧
      t≤localBlockSize G cap i*(37*localBlockSize G cap j+8)+6*T+105+22*Nat.clog 2 (k+1) ∧
      GramBankContext side x z T q cap raw bit label out atlas axes f ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory)
        (fun e=>e.valid G cap ∧ e.groupRow=i ∧ e.groupColumn=j) a f ∧
      (∀ addr,addr<out ∨ out+2*(G*cap+1)^2≤addr → f.memory addr=a.memory addr) ∧
      (∀ h,observedGramKept side h → f.indices h=a.indices h) ∧
      ∀ h,4≤h → h∉[191407,190440,190441,191408,191630,191631,191632] → f.registers h=a.registers h:=by
  intro G D
  let b:=modelBlock out G cap atlas D axes i j
  have safe:b.Live:=v.live rowFit colFit
  have org:axisBlock (a.indices 193140) (a.indices 193141) (a.indices (atlasBasePort side)) (a.indices (atlasStridePort side))
      (axes i) (axes j)=b:=by rw [v.outPtr,v.width,v.source,v.dim];rfl
  obtain ⟨t,f,op,hf,cost,w,ix,re⟩:=execute_observed_gram_block a pc v.reader v.model row col rowFit colFit (org.symm ▸ safe)
  simp only [org] at cost w
  have rows:b.rows=localBlockSize G cap i:=v.model.sizes i rowFit
  have cols:b.cols=localBlockSize G cap j:=v.model.sizes j colFit
  rw [rows,cols] at cost
  have done:Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory)
      (fun e=>e.valid G cap ∧ e.groupRow=i ∧ e.groupColumn=j) a f:=by
    constructor
    · intro e use
      obtain ⟨valid,gr,gc⟩:=use
      have pos:=model_address v.model out atlas D e valid
      have zrow:=valid.2.2.1;have zcol:=valid.2.2.2
      rw [gr] at zrow;rw [gc] at zcol;rw [gr,gc] at pos
      rw [←pos];unfold modelWord;rw [gr,gc]
      exact w.done (e.row,e.col) ⟨cols.symm ▸ zcol,rows.symm ▸ zrow⟩
    · intro y away;apply w.outside;intro ij ok
      let e:LocalEntry:=⟨i,j,ij.1,ij.2⟩
      have valid:e.valid G cap:=⟨rowFit,colFit,rows ▸ ok.2,cols ▸ ok.1⟩
      have pos:=model_address v.model out atlas D e valid
      have h:=away e ⟨valid,rfl,rfl⟩
      change b.address ij.1 ij.2=localWord out G cap e at pos
      rw [pos];exact h
  have frame(y:ℕ)(outside:y<out ∨ out+2*(G*cap+1)^2≤y):f.memory y=a.memory y:=by
    apply done.outside;intro e used
    obtain ⟨lo,hi⟩:=local_word_extent (out:=out) used.1;omega
  refine ⟨t,f,op,hf,cost,v.transfer ix ?_,done,frame,ix,re⟩
  intro y lower _;exact frame y (Or.inr (v.recordsAbove.trans lower))
theorem model_word_from_prefix {k T q cap raw bit label out atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}{a:MachineState}
    (v:GramBankContext side x z T q cap raw bit label out atlas axes a)(e:LocalEntry)(valid:e.valid ((T+1)*1681) cap)
    {m m':ℕ→ℝ}(eq:∀ y,y<out → m y=m' y):
    modelWord out ((T+1)*1681) cap atlas ((T+1)*k*q+k+1) axes m e=
    modelWord out ((T+1)*1681) cap atlas ((T+1)*k*q+k+1) axes m' e:=
  Block.entry_before _ (v.live valid.1 valid.2.1) _ _ eq
end NLARootBatch.LocalTarget
end
