module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceGramBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
open scoped BigOperators
def localGramRow(side:Bool):=Scan.code 193241 193242 (nextGramColumn side)
def gramPairFee(G cap T k i j:ℕ):ℕ:=localBlockSize G cap i*(37*localBlockSize G cap j+8)+6*T+108+22*Nat.clog 2 (k+1)
theorem scan_gram_row {k T q cap raw bit label out atlas i:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(view:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (row:a.indices 193240=i)(col:a.indices 193241=0)(count:a.indices 193242=(T+1)*1681+1)(rowFit:i≤(T+1)*1681):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f,execute (localGramRow side) t a=some f ∧ Halted (localGramRow side) f ∧
      t≤(∑ j∈Finset.range (G+1),(gramPairFee G cap T k i j+2))+1 ∧
      GramBankContext side x z T q cap raw bit label out atlas axes f ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory)
        (fun e=>e.valid G cap ∧ e.groupRow=i) a f ∧
      (∀ y,gramColumnKept side y → f.indices y=a.indices y) ∧ ∀ y,gramRealKept y → f.registers y=a.registers y:=by
  intro G D
  let p:=localWord out G cap
  let val:=modelWord out G cap atlas D axes a.memory
  let selected:=fun e:LocalEntry=>e.valid G cap ∧ e.groupRow=i
  let hist:=fun (_:ℕ)(f:MachineState)=>GramBankContext side x z T q cap raw bit label out atlas axes f ∧
    (∀ y,gramColumnKept side y → f.indices y=a.indices y) ∧ ∀ y,gramRealKept y → f.registers y=a.registers y
  have apart (e v:LocalEntry)(he:selected e)(hv:selected v)(strict:e.groupColumn<v.groupColumn):
      p e+2≤p v ∨ p v+2≤p e:=local_word_separate he.1 hv.1 (fun eq=>by rw [eq] at strict;omega)
  have step(j:ℕ)(s:MachineState)(bound:j<G+1)(previous:hist j s)(prev:Writes p val (fun e=>selected e ∧ e.groupColumn<j) a s)
      (rank:s.indices 193241=j)(lim:s.indices 193242=G+1):
      ∃ t f,execute (nextGramColumn side) t {s with pc:=0}=some f ∧ Halted (nextGramColumn side) f ∧
      t≤gramPairFee G cap T k i j ∧ hist (j+1) f ∧ Writes p val (fun e=>selected e ∧ e.groupColumn=j) s f ∧
      f.indices 193241=j+1 ∧ f.indices 193242=G+1:=by
    let c:MachineState:={s with pc:=0}
    obtain ⟨ctx,si,sr⟩:=previous
    have live:GramBankContext side x z T q cap raw bit label out atlas axes c:=ctx.after_counter (f:=c) rfl (fun _ _=>rfl)
    have rowC:c.indices 193240=i:=(si _ (by cases side <;>decide)).trans row
    have old(y:ℕ)(low:y<out):c.memory y=a.memory y:=by
      apply prev.outside;intro e used;have bnd:out≤p e:=(local_word_extent used.1.1).1;omega
    obtain ⟨t,f,op,hf,fee,v,w,inc,ix,re⟩:=next_gram_column c rfl live rowC rank rowFit (by change j≤G;omega)
    refine ⟨t,f,op,hf,fee,⟨v,fun u ok=>(ix u ok).trans (si u ok),fun u ok=>(re u ok).trans (sr u ok)⟩,?_,inc,
      (ix _ (by cases side <;>decide)).trans lim⟩
    constructor
    · intro e use;obtain ⟨⟨valid,g⟩,jj⟩:=use
      exact (w.done e ⟨valid,g,jj⟩).trans (model_word_from_prefix live e valid old)
    · intro y dis;exact w.outside y (fun e hit=>dis e ⟨⟨hit.1,hit.2.1⟩,hit.2.2⟩)
  obtain ⟨t,f,op,hf,cost,last,write,_,_⟩:=scan_distinct_writes 193241 193242 (G+1) (nextGramColumn side)
    p val selected LocalEntry.groupColumn (gramPairFee G cap T k i) hist a apart step ⟨view,fun _ _=>rfl,fun _ _=>rfl⟩ col count
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at op
  have ctx:GramBankContext side x z T q cap raw bit label out atlas axes {f with pc:=Scan.finish (nextGramColumn side)}:=
    last.1.after_counter (f:={f with pc:=Scan.finish (nextGramColumn side)}) rfl (fun _ _=>rfl)
  have w:Writes p val selected a f:=write.mono (by
    intro e;constructor
    · rintro ⟨use,_⟩;exact use
    · intro use;exact ⟨use,Nat.lt_succ_of_le use.1.2.1⟩)
  exact ⟨_,_,op,hf,cost,ctx,⟨w.done,w.outside⟩,last.2.1,last.2.2⟩
end NLARootBatch.LocalTarget
end

