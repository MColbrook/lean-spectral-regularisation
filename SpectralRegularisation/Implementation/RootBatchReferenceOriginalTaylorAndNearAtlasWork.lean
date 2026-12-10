module

public import SpectralRegularisation.Implementation.RootBatchReferenceBuildTaylorInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWholeTaylorSingletonAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCoactiveAtlasRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def originalTaylorAndNearAtlas(side:Bool):=sequenceProgram (buildTaylorInputs side) (sweepMixedMoments side)
theorem original_taylor_and_near_atlas {n d p floor T start r s:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor T start r s side x U R a)(ctrl:ProductCacheControls n d p start a)
    (space:TicketSpatialSource x T start (a.indices 31) a)(np:1≤n)(rad:∀i,‖x i‖≤2)(unit:∀c,(∑i,Complex.normSq (U i c))≤1):
    let B:=a.indices 31
    let k:=n-d
    let q:=r*s
    let E:=B+featureSlabSize T k q
    let W:=(T+1)*k*q
    let D:=W+k+1
    let A:=pairScheduleEnd (productSlabEnd E k q (T+1)) T k
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃t f,execute (originalTaylorAndNearAtlas side) t a=some f ∧ Halted (originalTaylorAndNearAtlas side) f ∧
      t≤taylorSetupClock T n k r s B p+((T+1)*((T+1)*(6561*k*ticketRowRate k B q+10*k)+k*(99*Nat.clog 2 (B+1)+252)+9)+1)+extraNearPrice T k q+1 ∧
      f.indices 192100=A ∧ f.indices 192101=D ∧ f.indices 192104=W ∧ (∀z,z<B → f.memory z=a.memory z) ∧
      (∀z:ℂ,‖z‖≤2 → ∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z T h →
        ∀g,h≤g → ∀j:Fin k,FirstCellRank x g j → sortedRankCell x g j∈acceptedKeys x z T g →
        ∀u v:Fin q,‖NLAPolynomialDegree.readComplex f.memory (measuredPairAddress A D k q g j.val h i.val u.val v.val) 0
          -trueTaylorPair x U G g h j i u v‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) ∧
      ∀z:ℂ,‖z‖≤2 → ∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z T h →
        ∀j:Fin k,firstFar z (x j) T=none → ∀b:Fin q,‖NLAPolynomialDegree.readComplex f.memory (trueNearAddress A D W k q h i.val b.val j.val) 0-
          trueNearValue x U G h i j b‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro B k q E W D A G
  obtain ⟨seed,bk,feat,old,t,b,go,hb,fee,ctx,level,rank,size,total,w,d0,base,originalRam⟩:=
    build_taylor_inputs side x U R a pc scene ctrl space np rad unit
  obtain ⟨u,f,run,hf,cost,grow,ix,mem,_,values⟩:=computed_mixed_atlas ctx level rank size total w (by rw [w,d0];omega)
  let out:=relocateState (buildTaylorInputs side).length f
  have low:B≤b.indices 192100:=ctx.topOld.trans ctx.oldLive
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ hf,?_,
    (ix _ (by decide +kernel)).trans base,(ix _ (by decide +kernel)).trans d0,(ix _ (by decide +kernel)).trans w,
    fun z before=>(mem z (before.trans_le low)).trans (originalRam z before),?_,?_⟩
  · change t+1+u≤_;dsimp only [k,B,q];omega
  · intro z zr h i first coarse g order j fj fine y v
    have ht: h≤T:=(first_far_some ((accepted_key_iff x z T h (spatialPermutation x h i)).mp coarse)).1
    have gt: g≤T:=(first_far_some ((accepted_key_iff x z T g (spatialPermutation x g j)).mp fine)).1
    have live:=coactive_window_row (bk.record h (by omega) i first) z rad zr order coarse fine
    have written:=(values h ht i first).1 g order gt j fj live y v
    change ‖NLAPolynomialDegree.readComplex f.memory (measuredPairAddress A D k q g j.val h i.val y.val v.val) 0-_‖≤_
    have address:b.indices 192100=A:=base
    have stride:b.indices 192101=D:=d0
    rw [←address,←stride];exact written
  · intro z zr h i first coarse j near beta
    have ht:h≤T:=(first_far_some ((accepted_key_iff x z T h (spatialPermutation x h i)).mp coarse)).1
    have inside:=unresolved_window_row (bk.record h (by omega) i first) z rad zr ht coarse near
    have actual:=(values h ht i first).2 beta j inside
    have address:b.indices 192100=A:=base
    have stride:b.indices 192101=D:=d0
    have singletonOffset:b.indices 192104=W:=w
    change ‖NLAPolynomialDegree.readComplex f.memory (trueNearAddress A D W k q h i.val beta.val j.val) 0-_‖≤_
    rw [←address,←stride,←singletonOffset];exact actual
end NLARootBatch.MomentGeometry
end
