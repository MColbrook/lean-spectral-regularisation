module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceRowSelectionWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFillSelectedWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWholeQueryPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def originalQueryRow(side:Bool):=sequenceProgram (selectSourceRow side) (fillSelectedWords side)
theorem SelectedLayout.pc {side:Bool}{k r T M s dst out raw atlas:ℕ}{a:MachineState}
    (v:SelectedLayout side k r T M s dst out raw atlas a)(p:ℕ):SelectedLayout side k r T M s dst out raw atlas {a with pc:=p}:=by
  cases v;constructor <;>assumption
theorem original_query_row {n k r τ M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z (τ+14) M s start frozen C G atlas a)(tgt:Fin n)(counter:a.indices 190453=tgt.val)
    (node:‖z tgt‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀i:Fin k,(if side then star (z tgt) else z tgt)≠x i):
    let T:=τ+14
    let m:=queryWidth T M s
    let pt:=if side then star (z tgt) else z tgt
    ∃ t f chosen axes,execute (originalQueryRow side) t a=some f ∧ Halted (originalQueryRow side) f ∧ t≤singleTargetPrice T k M s r ∧
      PublishedTargetWords x U (cf tgt) pt T M s (targetCBase C m tgt.val) (targetGBase G m tgt.val) atlas a.memory chosen axes f.memory ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2*(T+1)+4*((T+1)*1681)+3 ∧
      (∀y,y<a.indices 31 → (y<targetCBase C m tgt.val ∨ targetCBase C m (tgt.val+1)≤y) →
       (y<targetGBase G m tgt.val ∨ targetGBase G m (tgt.val+1)≤y) → f.memory y=a.memory y) ∧
      (∀j,selectSourceI j → filledIndex side j → f.indices j=a.indices j) ∧
      ∀j,selectSourceR j → filledReal j → f.registers j=a.registers j:=by
  intro T m pt
  obtain ⟨u,b,path,hb,cost,layout,source,records,near,low,high,keep,ix,re⟩:=select_source_row a pc ctx tgt counter node rad sep
  let c:MachineState:={b with pc:=0}
  let dst:=targetCBase C m tgt.val
  let out:=targetGBase G m tgt.val
  let raw:=a.indices 31+2*(T+1)
  have cLe:C≤dst:=by dsimp [dst,targetCBase];omega
  have gLe:G≤out:=by dsimp [out,targetGBase];omega
  have oldSize:=ctx.allocated
  change targetGBase G m n≤a.indices 31 at oldSize
  have cold:levelOutput dst M s (T+1)+2≤G:=calc
    levelOutput dst M s (T+1)+2=targetCBase C m (tgt.val+1):=last_coefficient_bound _ _ _ _ _
    _≤targetCBase C m n:=cbase_mono _ _ tgt.isLt
    _≤G:=ctx.ordered
  have gb:out+2*m^2≤a.indices 31:=calc
    out+2*m^2=targetGBase G m (tgt.val+1):=last_gram_bound _ _ _
    _≤targetGBase G m n:=gbase_mono _ _ tgt.isLt
    _≤a.indices 31:=oldSize
  have src:NearSource side x U (cf tgt) (z tgt) tgt frozen c:=source.move (fun _ _=>rfl) (fun _ _=>rfl)
  have rawLive:raw≤c.indices 31:=by change raw+4*((T+1)*1681)≤b.indices 31 at low;change raw≤b.indices 31;omega
  have da:atlas+2*((T+1)*k*(r*s)+k+1)^2≤out:=le_trans ctx.atlasBefore (le_trans cLe (by dsimp [dst];have :=cbase_mono C m (Nat.le_of_lt tgt.isLt);have a0:=ctx.ordered;change targetCBase C m n≤G at a0;omega))
  obtain ⟨v,f,axes,run,hf,fee,w,grow,cap,after,fi,fr⟩:=fill_selected_words c rfl (layout.pc 0) src records near (ctx.frozenBefore.trans cLe)
    (cold.trans gLe) (gb.trans (by change a.indices 31≤raw;dsimp [raw];omega)) da rawLive apart
  have restore:PublishedTargetWords x U (cf tgt) pt T M s dst out atlas a.memory c axes f.memory:=w.atlas_snapshot (by
    intro y small;apply keep;have aa:=ctx.atlasBefore
    have gg:=gbase_mono G m (Nat.zero_le n);have cs:=ctx.ordered
    change targetCBase C m n≤G at cs
    have cc:C≤targetCBase C m n:=by unfold targetCBase;omega
    change G+2*(0*m*m)≤targetGBase G m n at gg
    omega)
  refine ⟨_,_,c,axes,execute_sequence _ _ _ _ _ _ _ path hb run,halted_sequence _ _ _ hf,?_,restore,?_,?_,?_,
    fun j h i=>(fi j i).trans (ix j h),fun j h i=>(fr j i).trans (re j h)⟩
  · unfold singleTargetPrice;dsimp only [T] at *;omega
  · change b.indices 31≤f.indices 31 at grow
    change a.indices 31≤f.indices 31
    dsimp only [T] at *;omega
  · change f.indices 31≤b.indices 31+2 at cap
    change f.indices 31≤_;dsimp only [T] at *;omega
  · intro y small oc og
    have rawBound:a.indices 31≤c.indices 31:=by dsimp only [raw] at rawLive;omega
    apply Eq.trans _ (keep y small)
    apply after y (small.trans_le rawBound)
    · rw [last_coefficient_bound];exact oc
    · change y < targetGBase G m tgt.val ∨ targetGBase G m tgt.val + 2*m^2 ≤ y
      rw [last_gram_bound];exact og
end NLARootBatch.LocalTarget
end
