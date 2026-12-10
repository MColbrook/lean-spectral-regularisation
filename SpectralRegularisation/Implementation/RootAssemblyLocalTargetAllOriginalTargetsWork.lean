module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetResetAndSweepWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllocateOriginalSideWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetManuscriptClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def allOriginalTargets(side:Bool):=sequenceProgram (allocateSideBanks side) (scanAllTargets side)
theorem all_original_targets {n k r τ M s start frozen atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (hier:QuerySource x (τ+14) start frozen a)(source:AllTargetSource side x U cf z frozen a)
    (ranks:max (a.indices 187430) (a.indices 187440)=M)(ord:a.indices 190379=s)
    (atlasPtr:a.indices (atlasBasePort side)=atlas)(stride:a.indices (atlasStridePort side)=(τ+14+1)*k*(r*s)+k+1)
    (count:a.indices (if side then 192135 else 192132)=(τ+14+1)*k*(r*s))(live:atlas+2*((τ+14+1)*k*(r*s)+k+1)^2≤a.indices 31)
    (nodes:∀i,‖z i‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀(j:Fin n)(i:Fin k),(if side then star (z j) else z j)≠x i):
    let T:=τ+14
    let m:=queryWidth T M s
    let C:=a.indices 31
    let G:=targetCBase C m n
    let growth:=2*(T+1)+4*((T+1)*1681)+3
    ∃t f,execute (allOriginalTargets side) t a=some f ∧ Halted (allOriginalTargets side) f ∧
      t≤n*(singleTargetPrice T k M s r+5)+24 ∧
      (∀i:Fin n,∃chosen axes,PublishedTargetWords x U (cf i) (if side then star (z i) else z i) T M s
        (targetCBase C m i.val) (targetGBase G m i.val) atlas a.memory chosen axes f.memory) ∧
      f.indices (targetCoefficientsPort side)=C ∧ f.indices (targetGramPort side)=G ∧ f.indices 187500=m ∧ f.indices 187515=n ∧
      targetGBase G m n≤f.indices 31 ∧ f.indices 31≤targetGBase G m n+n*growth ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ (∀j,sideAllocationKept side j → traversalIndex side j → f.indices j=a.indices j) ∧
      ∀j,traversalReal j → f.registers j=a.registers j:=by
  intro T m C G growth
  obtain ⟨b,op,hb,ctx,front,mem,re,ix⟩:=allocate_original_side a pc hier source ranks ord atlasPtr stride count live
  let c:MachineState:={b with pc:=0}
  have sc:SideQueryContext side x U cf z T M s start frozen C G atlas c:=ctx.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨v,f,run,hf,fee,done,words,lo,hi,w,fi,fr⟩:=reset_and_sweep c rfl sc nodes rad sep apart
  have raw:c.indices 31=targetGBase G m n:=front
  have old:c.memory=a.memory:=mem
  have Cg:C≤G:=by dsimp [G,targetCBase];omega
  have Gend:G≤targetGBase G m n:=by unfold targetGBase;omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ op hb run,halted_sequence _ _ _ hf,by change 20+1+v≤_;dsimp only [T] at *;omega,
    ?_,done.coefficient,done.gram,done.width,done.order,raw ▸ lo,raw ▸ hi,?_,fun j h ok=>(fi j ok).trans (ix j h),
    fun j ok=>(fr j ok).trans (congrFun re j)⟩
  · intro i;obtain ⟨chosen,axes,word⟩:=words i
    exact ⟨chosen,axes,by rw [←old];exact word⟩
  · intro y small
    change y<C at small
    exact (w y (by rw [raw];omega) (Or.inl small) (Or.inl (small.trans_le Cg))).trans (congrFun old y)
end NLARootBatch.LocalTarget
end
