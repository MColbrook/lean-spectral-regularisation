module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceGramRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
open scoped BigOperators
def allTargetGram(side:Bool):=Scan.code 193240 193242 (nextGramRow side)
def allGramFee(G cap T k:ℕ):ℕ:=(∑ i∈Finset.range (G+1),((∑ j∈Finset.range (G+1),(gramPairFee G cap T k i j+2))+5+2))+1
theorem all_target_gram {k T q cap raw bit label out atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (a:MachineState)(pc:a.pc=0)(view:GramBankContext side x z T q cap raw bit label out atlas axes a)
    (row:a.indices 193240=0)(col:a.indices 193241=0)(count:a.indices 193242=(T+1)*1681+1):
    let G:=(T+1)*1681
    let D:=(T+1)*k*q+k+1
    ∃ t f,execute (allTargetGram side) t a=some f ∧ Halted (allTargetGram side) f ∧ t≤allGramFee G cap T k ∧
      GramBankContext side x z T q cap raw bit label out atlas axes f ∧
      Writes (localWord out G cap) (modelWord out G cap atlas D axes a.memory) (fun e=>e.valid G cap) a f ∧
      (∀ y,y<out ∨ out+2*(G*cap+1)^2≤y → f.memory y=a.memory y) ∧
      (∀ u,gramRowKept side u → f.indices u=a.indices u) ∧ ∀ u,gramRealKept u → f.registers u=a.registers u:=by
  intro G D
  let p:=localWord out G cap
  let val:=modelWord out G cap atlas D axes a.memory
  let selected:=fun e:LocalEntry=>e.valid G cap
  let hist:=fun (_:ℕ)(b:MachineState)=>GramBankContext side x z T q cap raw bit label out atlas axes b ∧ b.indices 193241=0 ∧
    (∀ u,gramRowKept side u → b.indices u=a.indices u) ∧ ∀ u,gramRealKept u → b.registers u=a.registers u
  let fee:=fun i=>(∑ j∈Finset.range (G+1),(gramPairFee G cap T k i j+2))+5
  have apart(e v:LocalEntry)(he:selected e)(hv:selected v)(strict:e.groupRow<v.groupRow):
      p e+2≤p v ∨ p v+2≤p e:=local_word_separate he hv (fun eq=>by rw [eq] at strict;omega)
  have step(i:ℕ)(b:MachineState)(bound:i<G+1)(st:hist i b)(prev:Writes p val (fun e=>selected e ∧ e.groupRow < i) a b)
      (rank:b.indices 193240=i)(lim:b.indices 193242=G+1):
      ∃ t f,execute (nextGramRow side) t {b with pc:=0}=some f ∧ Halted (nextGramRow side) f ∧ t≤fee i ∧
        hist (i+1) f ∧ Writes p val (fun e=>selected e ∧ e.groupRow=i) b f ∧ f.indices 193240=i+1 ∧ f.indices 193242=G+1:=by
    let c:MachineState:={b with pc:=0}
    obtain ⟨ctx,zero,li,lr⟩:=st
    have live:GramBankContext side x z T q cap raw bit label out atlas axes c:=ctx.after_counter (f:=c) rfl (fun _ _=>rfl)
    have old(y:ℕ)(low:y<out):c.memory y=a.memory y:=by
      apply prev.outside;intro e use;have lo:out≤p e:=(local_word_extent use.1).1;omega
    obtain ⟨u,f,op,hf,cost,v,w,inc,newCol,ix,re⟩:=advance_gram_row c rfl live rank zero lim (by change i≤G;omega)
    refine ⟨u,f,op,hf,cost,⟨v,newCol,fun j ok=>(ix j ok).trans (li j ok),fun j ok=>(re j ok).trans (lr j ok)⟩,?_,inc,
      (ix _ (by cases side <;>decide)).trans lim⟩
    constructor
    · intro e use;exact (w.done e use).trans (model_word_from_prefix live e use.1 old)
    · intro y dis;exact w.outside y dis
  obtain ⟨t,f,op,hf,cost,st,write,_,_⟩:=scan_distinct_writes 193240 193242 (G+1) (nextGramRow side)
    p val selected LocalEntry.groupRow fee hist a apart step ⟨view,col,fun _ _=>rfl,fun _ _=>rfl⟩ row count
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at op
  let g:MachineState:={f with pc:=Scan.finish (nextGramRow side)}
  have result:GramBankContext side x z T q cap raw bit label out atlas axes g:=st.1.after_counter (f:=g) rfl (fun _ _=>rfl)
  have w:Writes p val selected a f:=write.mono (by
    intro e;constructor
    · exact And.left
    · intro use;exact ⟨use,Nat.lt_succ_of_le use.1⟩)
  refine ⟨_,g,op,hf,cost,result,⟨w.done,w.outside⟩,?_,st.2.2.1,st.2.2.2⟩
  intro y outside;apply w.outside;intro e use
  have lo:out≤p e:=(local_word_extent use).1
  have hi:p e+2≤out+2*(G*cap+1)^2:=(local_word_extent use).2
  omega
end NLARootBatch.LocalTarget
end

