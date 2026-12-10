module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorExitCoarsePortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteMixedAtlasLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def occupiedAtlasBlock(side:Bool):=sequenceProgram (atlasCoarseBody side) measuredNearCoarse
theorem run_occupied_mixed_atlas {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(live:AtlasCurrent a g)(pc:g.pc=0)(hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i)
    (order:g.indices 190345=h)(position:g.indices 190521=i.val)(dim:g.indices 190522=n-d)
    (width:a.indices 192104=(T+1)*(n-d)*(r*s))(cap:a.indices 192104+(n-d)≤a.indices 192101):
    let k:=n-d
    let q:=r*s
    let I:=bk.record h hl i first
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let A:=a.indices 192100
    let D:=a.indices 192101
    let W:=a.indices 192104
    ∃t f,execute (occupiedAtlasBlock side) t g=some f ∧ Halted (occupiedAtlasBlock side) f ∧
      t≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+99*Nat.clog 2 (top+1)+188+
        (q*(I.rows.length*(58+11*Nat.clog 2 (k+1))+8)+6) ∧ g.indices 31≤f.indices 31 ∧
      (∀z,coarseAtlasKept z → coarseFetchKeeps z → singletonBetaIndexPrivate (some z)=false → f.indices z=g.indices z) ∧
      (∀z,z<A → f.memory z=g.memory z) ∧
      (∀z,z<g.indices 31 → ¬atlasColumnRegion A D k q h i.val z → f.memory z=g.memory z) ∧
      (∀g,h≤g → g≤T → completeLevelMoment (s:=s) x U G h g i I.rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory) ∧
      completeNearMoments (s:=s) x U G h i I.rows A D W (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  intro k q I G A D W
  obtain ⟨t,b,ex,hb,bill,grow,ix,below,other,ports,tay⟩:=run_occupied_atlas_with_ports ctx live pc hl i first order position dim
  let c:MachineState:={b with pc:=0}
  have cur:AtlasCurrent a c:=⟨live.grow.trans grow,fun z safe=>(ix z safe.1 safe.2.1).trans (live.ix z safe),
    fun z lo=>(below z lo).trans (live.freeze z lo)⟩
  have portC:NearCoarsePorts c k q h i.val E I.rows.length I.cols.length I.rowPtr:=
    ⟨ports.dimension,ports.width,ports.level,ports.rank,ports.start,ports.stride,ports.rowCount,ports.colCount,ports.rowList⟩
  obtain ⟨u,f,run,hf,fee,front,fi,low,ext,near⟩:=measured_near_coarse ctx cur rfl hl i first portC
  have fit:(h*k+i.val)*q+q≤D:=atlas_coarse_fits hl i.isLt ctx.capacity
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb run,halted_sequence _ _ _ hf,?_,front.symm ▸ grow,
    fun z one two three=>(fi z three).trans (ix z one two),fun z lo=>(low z lo).trans (below z lo),?_,?_,near⟩
  · change t+1+u≤_;dsimp only [k,q,I] at bill fee ⊢;omega
  · intro z lo outside;apply Eq.trans _ (other z lo (fun hit=>outside (coarse_touch_in_column ctx.capacity hit)))
    apply ext z;intro beta j
    constructor
    · intro eq;apply outside;rw [eq];exact near_word_region (off:=0) cap (I.rows.get j).isLt beta.isLt (by decide)
    · intro eq;apply outside;rw [eq];exact near_word_region (off:=1) cap (I.rows.get j).isLt beta.isLt (by decide)
  · intro g hg gt j fj hit alpha beta
    let P:=measuredPairAddress A D k q g j.val h i.val alpha.val beta.val
    have hi:(g*k+j.val)*q+alpha.val<W:=by
      have all: (g*k+j.val)*q+q≤W:=atlas_coarse_fits (T:=T) (h:=g) (by omega) j.isLt width.ge
      have al:=alpha.isLt;omega
    have keep(o:ℕ)(ho:o<2):f.memory (P+o)=b.memory (P+o):=by
      apply ext;intro gamma v
      have col:(h*k+i.val)*q+beta.val<D:=by have bb:=beta.isLt;omega
      have col':(h*k+i.val)*q+gamma.val<D:=by have bb:=gamma.isLt;omega
      exact ⟨distinct_near_taylor ho (by decide : 0<2) beta.isLt gamma.isLt hi col col',
        distinct_near_taylor ho (by decide : 1<2) beta.isLt gamma.isLt hi col col'⟩
    have pair:NLAPolynomialDegree.readComplex f.memory P 0=NLAPolynomialDegree.readComplex b.memory P 0:=
      read_complex_words P 0 (keep 0 (by decide)) (keep 1 (by decide))
    change ‖NLAPolynomialDegree.readComplex f.memory P 0-_‖≤_;rw [pair];exact tay g hg gt j fj hit alpha beta
end NLARootBatch.MomentGeometry
end
