module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepProgramWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentBranchFeatureProductsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
variable {n d p floor start levels feat q base h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
theorem run_product_rank (book:StaticFeatureCache p floor start levels feat q side x R a)(j:Fin (n-d))(hl:h<levels)
    (lay:ProductLayout base feat (n-d) q levels a)(controls:ProductCacheControls n d p start a)
    (hist:ProductSweepPrefix book base h j.val s):
    ∃t f,execute (productRankStep side) t {s with pc:=0}=some f ∧ Halted (productRankStep side) f ∧
        t≤40+conditionalFeatureTime book base h hl j ∧ ProductSweepPrefix book base h (j.val+1) f:=by
  let s0:MachineState:={s with pc:=0}
  have h0:ProductSweepPrefix book base h j.val s0:=hist.pc 0
  obtain ⟨u,z,scan,hz,price,mem,_,flag,binary,zero,ix,rr⟩:=prepare_spatial_rank x h start j s0 rfl (h0.current_level controls hl) h0.rank
  let z0:MachineState:={z with pc:=0}
  have h1:ProductSweepPrefix book base h j.val z0:=(h0.after_rank_inspection mem ix rr).pc 0
  obtain ⟨v,g,choose,hg,fee,updated⟩:=branch_feature_products book j hl (s:=z0) rfl lay controls h1 flag binary zero
  have ix1(i:ℕ)(hi:i∈productControlPorts):z0.indices i=s0.indices i:=by
    have good:∀i∈productControlPorts,i∉rankIndexChanges:=by decide +kernel
    exact ix i (good i hi)
  have rr1(i:ℕ)(hi:i∈productControlReals):z0.registers i=s0.registers i:=by
    have good:∀i∈productControlReals,i∉rankRealChanges:=by decide +kernel
    exact rr i (good i hi)
  have eff:ProductRankEffect book base h hl j s0 g:=rank_effect_after_read updated (ix 31 (by decide)) mem ix1 rr1
  let c:=relocateState prepareSpatialRank.length g
  have entered:=execute_sequence _ _ _ _ _ _ _ scan hz choose
  have henter:Halted (sequenceProgram prepareSpatialRank (spatialBranch (cellProducts side))) c:=halted_sequence _ _ _ hg
  let c0:MachineState:={c with pc:=0}
  let y:=run bumpRank c0
  let f:=relocateState (sequenceProgram prepareSpatialRank (spatialBranch (cellProducts side))).length y
  obtain ⟨inc,halt,_⟩:=program_correct bumpRank c0 rfl
  have num:g.indices 190521=j.val:=(eff.ix _ (by decide) (by decide)).trans h0.rank
  have pos:f.indices 190521=j.val+1:=by
    change (run bumpRank c0).indices 190521=_
    simp [bumpRank,run,applyAssignment,destination,value,c0,c,relocateState,num]
  have untouched(i:ℕ)(u:i≠190521)(v:i≠190529):f.indices i=g.indices i:=by
    change (run bumpRank c0).indices i=c0.indices i
    simp [bumpRank,run,applyAssignment,destination,value,Function.update_apply,u,v]
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ entered henter inc,halted_sequence _ _ _ halt,?_,?_⟩
  · change u+1+v+1+2≤40+conditionalFeatureTime book base h hl j;omega
  · exact advance_product_prefix h0 eff pos untouched (run_reals bumpRank c0) (run_memory bumpRank c0)
end NLARootBatch.MomentConstruction
end
