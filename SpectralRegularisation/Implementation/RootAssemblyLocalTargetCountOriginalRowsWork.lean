module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanInvariantWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWholeQueryPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
theorem count_original_rows {n k r T M s start frozen C G atlas growth fee:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(body:Program)(indexKept realKept:ℕ→Prop)(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z T M s start frozen C G atlas a)(zero:a.indices 190453=0)
    (step:∀j b,j<n → SideQueryContext side x U cf z T M s start frozen C G atlas b → b.indices 190453=j →
       ∃t f, ∃h:j<n,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤fee ∧
       SideQueryContext side x U cf z T M s start frozen C G atlas f ∧ b.indices 31≤f.indices 31 ∧ f.indices 31≤b.indices 31+growth ∧
       (∃chosen axes,PublishedTargetWords x U (cf ⟨j,h⟩) (if side then star (z ⟨j,h⟩) else z ⟨j,h⟩) T M s
         (targetCBase C (queryWidth T M s) j) (targetGBase G (queryWidth T M s) j) atlas b.memory chosen axes f.memory) ∧
       (∀y,y<b.indices 31 → (y<targetCBase C (queryWidth T M s) j ∨ targetCBase C (queryWidth T M s) (j+1)≤y) →
         (y<targetGBase G (queryWidth T M s) j ∨ targetGBase G (queryWidth T M s) (j+1)≤y) → f.memory y=b.memory y) ∧
       f.indices 190453=j+1 ∧ (∀u,indexKept u → f.indices u=b.indices u) ∧ ∀u,realKept u → f.registers u=b.registers u):
    ∃t f,execute (Scan.code 190453 187515 body) t a=some f ∧ Halted (Scan.code 190453 187515 body) f ∧ t≤n*(fee+2)+1 ∧
      TargetPrefix side x U cf z T M s start frozen C G atlas growth a n f ∧
      (∀u,indexKept u → f.indices u=a.indices u) ∧ ∀u,realKept u → f.registers u=a.registers u:=by
  let I:=fun j b=>TargetPrefix side x U cf z T M s start frozen C G atlas growth a j b ∧
    (∀u,indexKept u → b.indices u=a.indices u) ∧ ∀u,realKept u → b.registers u=a.registers u
  have advance(j:ℕ)(b:MachineState)(fit:j<n)(p:I j b)(rank:b.indices 190453=j)(_lim:b.indices 187515=n):
      ∃u f,execute body u {b with pc:=0}=some f ∧ Halted body f ∧ u≤fee ∧ I (j+1) f ∧
      f.indices 190453=j+1 ∧ f.indices 187515=n:=by
    obtain ⟨u,f,_,op,hf,bill,next,grow,top,w,mem,inc,fi,fr⟩:=step j b fit p.1.ctx rank
    exact ⟨_,_,op,hf,bill,⟨p.1.advance fit next grow top w mem,fun i ok=>(fi i ok).trans (p.2.1 i ok),fun i ok=>(fr i ok).trans (p.2.2 i ok)⟩,inc,next.order⟩
  obtain ⟨t,f,op,hf,bill,done,_⟩:=scan_by_local_price 190453 187515 n body I (fun _=>fee) advance a ⟨TargetPrefix.initial ctx,fun _ _=>rfl,fun _ _=>rfl⟩ zero ctx.order
  have same:{a with pc:=0}=a:=by rw [←pc]
  rw [same] at op
  let g:MachineState:={f with pc:=Scan.finish body}
  have last:SideQueryContext side x U cf z T M s start frozen C G atlas g:=done.1.ctx.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have finalMem:TargetPrefix side x U cf z T M s start frozen C G atlas growth a n g:=
    ⟨last,done.1.initiallyAllocated,done.1.increasing,done.1.frontier,done.1.written,done.1.priorMemory⟩
  exact ⟨t,g,op,hf,by simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] using bill,finalMem,done.2⟩
end NLARootBatch.LocalTarget
end
