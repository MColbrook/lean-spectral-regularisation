module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideQueryContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
structure TargetPrefix {n k r:ℕ}(side:Bool)(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin n→Fin r→ℂ)(z:Fin n→ℂ)
    (T M s start frozen C G atlas growth:ℕ)(entry:MachineState)(j:ℕ)(a:MachineState):Prop where
  ctx:SideQueryContext side x U cf z T M s start frozen C G atlas a
  initiallyAllocated:targetGBase G (queryWidth T M s) n≤entry.indices 31
  increasing:entry.indices 31≤a.indices 31
  frontier:a.indices 31≤entry.indices 31+j*growth
  written:∀i:Fin n,i.val<j → ∃ chosen axes,PublishedTargetWords x U (cf i) (if side then star (z i) else z i) T M s
    (targetCBase C (queryWidth T M s) i.val) (targetGBase G (queryWidth T M s) i.val) atlas entry.memory chosen axes a.memory
  priorMemory:∀y,y<entry.indices 31 → (y<C ∨ targetCBase C (queryWidth T M s) j≤y) →
    (y<G ∨ targetGBase G (queryWidth T M s) j≤y) → a.memory y=entry.memory y
theorem TargetPrefix.initial {n k r T M s start frozen C G atlas growth:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}{a:MachineState}(v:SideQueryContext side x U cf z T M s start frozen C G atlas a):
    TargetPrefix side x U cf z T M s start frozen C G atlas growth a 0 a:=
  ⟨v,v.allocated,le_rfl,by simp,fun _ h=>by omega,fun _ _ _ _=>rfl⟩
theorem TargetPrefix.advance {n k r T M s start frozen C G atlas growth j:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}{entry a f:MachineState}(v:TargetPrefix side x U cf z T M s start frozen C G atlas growth entry j a)
    (fit:j<n)(next:SideQueryContext side x U cf z T M s start frozen C G atlas f)
    (grow:a.indices 31≤f.indices 31)(bill:f.indices 31≤a.indices 31+growth)
    (row:∃chosen axes,PublishedTargetWords x U (cf ⟨j,fit⟩) (if side then star (z ⟨j,fit⟩) else z ⟨j,fit⟩) T M s
      (targetCBase C (queryWidth T M s) j) (targetGBase G (queryWidth T M s) j) atlas a.memory chosen axes f.memory)
    (mem:∀y,y<a.indices 31 → (y<targetCBase C (queryWidth T M s) j ∨ targetCBase C (queryWidth T M s) (j+1)≤y) →
      (y<targetGBase G (queryWidth T M s) j ∨ targetGBase G (queryWidth T M s) (j+1)≤y) → f.memory y=a.memory y):
    TargetPrefix side x U cf z T M s start frozen C G atlas growth entry (j+1) f:=by
  let m:=queryWidth T M s
  have cle:∀v,C≤targetCBase C m v:=by intro i;unfold targetCBase;omega
  have gle:∀v,G≤targetGBase G m v:=by intro i;unfold targetGBase;omega
  have cLeG:C≤G:=(cle n).trans v.ctx.ordered
  have cm:=cbase_mono C m (Nat.le_succ j)
  have gm:=gbase_mono G m (Nat.le_succ j)
  change targetCBase C m j≤targetCBase C m (j+1) at cm
  change targetGBase G m j≤targetGBase G m (j+1) at gm
  change ∀y,y<a.indices 31 → (y<targetCBase C m j ∨ targetCBase C m (j+1)≤y) →
    (y<targetGBase G m j ∨ targetGBase G m (j+1)≤y) → f.memory y=a.memory y at mem
  refine ⟨next,v.initiallyAllocated,v.increasing.trans grow,?_,?_,?_⟩
  · rw [Nat.succ_mul];have:=v.frontier;omega
  · intro i prior
    by_cases last:i.val=j
    · have eq:i=(⟨j,fit⟩:Fin n):=Fin.ext last
      subst i
      obtain ⟨chosen,axes,words⟩:=row
      refine ⟨chosen,axes,words.atlas_snapshot ?_⟩
      intro y low
      have less:y<C:=low.trans_le v.ctx.atlasBefore
      have oldTop:targetGBase G m n≤entry.indices 31:=v.initiallyAllocated
      exact v.priorMemory y (less.trans_le (cLeG.trans ((gle n).trans oldTop))) (Or.inl less) (Or.inl (less.trans_le cLeG))
    · have small:i.val<j:=by omega
      obtain ⟨chosen,axes,words⟩:=v.written i small
      refine ⟨chosen,axes,words.next_target small fit v.ctx.ordered (fun y under=>mem y (under.trans_le v.ctx.allocated))⟩
  · intro y old awayC awayG
    change y<C ∨ targetCBase C m (j+1)≤y at awayC
    change y<G ∨ targetGBase G m (j+1)≤y at awayG
    have hC:=cle j;have hG:=gle j
    have w:=v.priorMemory y old (by change y<C ∨ targetCBase C m j≤y;omega) (by change y<G ∨ targetGBase G m j≤y;omega)
    exact (mem y (old.trans_le v.increasing) (by omega) (by omega)).trans w
end NLARootBatch.LocalTarget
end
