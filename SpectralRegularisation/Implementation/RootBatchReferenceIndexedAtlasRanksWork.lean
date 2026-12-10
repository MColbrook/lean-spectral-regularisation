module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorAtlasProgramWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteCoarseAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def allAtlasKept(z:ℕ):Prop:=coarseAtlasKept z ∧ coarseFetchKeeps z ∧ z∉rankIndexChanges ∧ z∉[192550,192551,192552,190345,190521,190529]
instance(z:ℕ):Decidable (allAtlasKept z):=inferInstanceAs (Decidable (_∧_∧_∧_))
structure AtlasCellScene (k T:ℕ) where
  cost:ℕ → ℕ → ℕ
  touched:ℕ → ℕ → ℕ → Prop
  hit:ℕ → ℕ → (ℕ → ℝ) → Prop
  arena:ℕ
  stable:∀ h j,∀{a f:ℕ → ℝ},(∀z,touched h j z → f z=a z) → hit h j a → hit h j f
  separate:∀ a,a≤T → ∀i:Fin k,∀ b,b≤T → ∀j:Fin k,a≠b ∨ i≠j → ∀z,touched a i.val z → ¬touched b j.val z
  live:∀h,h≤T → ∀j:Fin k,∀z,touched h j.val z → z<arena
structure AtlasCellsPrefix {k T:ℕ}(c:AtlasCellScene k T)(a:MachineState)(h j:ℕ)(f:MachineState):Prop where
  height:f.indices 190345=h
  rank:f.indices 190521=j
  dimension:f.indices 190522=k
  levels:f.indices 190524=T+1
  grows:a.indices 31≤f.indices 31
  ix:∀z,allAtlasKept z → f.indices z=a.indices z
  frozen:∀z,z<a.indices 192100 → f.memory z=a.memory z
  outside:∀z,z<a.indices 31 → (∀u,u≤T → ∀i:Fin k,featureEarlier h j u i.val → ¬c.touched u i.val z) → f.memory z=a.memory z
  done:∀u,u≤T → ∀i:Fin k,featureEarlier h j u i.val → c.hit u i.val f.memory
theorem indexed_atlas_ranks {k T:ℕ}(rankCode:Program)(c:AtlasCellScene k T)(a:MachineState)
    (lev:a.indices 190345=0)(rank:a.indices 190521=0)(dim:a.indices 190522=k)(total:a.indices 190524=T+1)
    (fits:c.arena≤a.indices 31)(one:∀h,h≤T → ∀j:Fin k,∀g:MachineState,AtlasCellsPrefix c a h j.val g → 
       ∃t f,execute rankCode t {g with pc:=0}=some f ∧ Halted rankCode f ∧ t≤c.cost h j.val ∧
         f.indices 190345=h ∧ f.indices 190521=j.val+1 ∧ g.indices 31≤f.indices 31 ∧
         (∀z,allAtlasKept z → f.indices z=g.indices z) ∧ (∀z,z<a.indices 192100 → f.memory z=g.memory z) ∧
         (∀z,z<g.indices 31 → ¬c.touched h j.val z → f.memory z=g.memory z) ∧ c.hit h j.val f.memory):
    ∃t f,execute (indexedSpatialSweep rankCode) t {a with pc:=0}=some f ∧ Halted (indexedSpatialSweep rankCode) f ∧
      t≤(∑h∈Finset.range (T+1),((∑j∈Finset.range k,(c.cost h j+2))+9))+1 ∧ AtlasCellsPrefix c a (T+1) 0 f ∧
      ∀h,h≤T → ∀j:Fin k,c.hit h j.val f.memory:=by
  let I:=AtlasCellsPrefix c a
  have init:I 0 0 a:=⟨lev,rank,dim,total,le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,
    by intro h _ i past;rcases past with lt|⟨_,lt⟩ <;>omega⟩
  have step(h j:ℕ)(g:MachineState)(hl:h<T+1)(jl:j<k)(v:I h j g):
      ∃t f,execute rankCode t {g with pc:=0}=some f ∧ Halted rankCode f ∧ t≤c.cost h j ∧ I h (j+1) f:=by
    obtain ⟨t,f,go,hf,fee,level,bump,grow,ix,mem,ext,done⟩:=one h (by omega) ⟨j,jl⟩ g v
    refine ⟨_,_,go,hf,fee,⟨level,bump,(ix _ (by decide +kernel)).trans v.dimension,(ix _ (by decide +kernel)).trans v.levels,
      v.grows.trans grow,fun z kept=>(ix z kept).trans (v.ix z kept),fun z lo=>(mem z lo).trans (v.frozen z lo),?_,?_⟩⟩
    · intro z inside good
      apply (ext z (inside.trans_le v.grows) (good h (by omega) ⟨j,jl⟩ (Or.inr ⟨rfl,by simp⟩))).trans
      apply v.outside z inside
      intro u ul i before;apply good u ul i
      rcases before with lo|⟨e,lo⟩
      · exact Or.inl lo
      · exact Or.inr ⟨e,by omega⟩
    · intro u ul i past
      by_cases now:u=h ∧ i.val=j
      · obtain ⟨rfl,eq⟩:=now;simpa only [eq] using done
      · have prev:featureEarlier h j u i.val:=by
          unfold featureEarlier at past ⊢;by_cases e:u=h
          · subst u;have ne:i.val≠j:=fun eq=>now ⟨rfl,eq⟩;omega
          · omega
        apply c.stable u i.val _ (v.done u ul i prev)
        intro z touched;apply ext z (((c.live u ul i z touched).trans_le fits).trans_le v.grows)
        apply c.separate u ul i h (by omega) ⟨j,jl⟩ _ z touched
        by_cases hsame:u=h
        · right;intro eq;apply now;exact ⟨hsame,congrArg Fin.val eq⟩
        · exact Or.inl hsame
  have next(h:ℕ)(g:MachineState)(hl:h<T+1)(v:I h k g):I (h+1) 0 (spatialNextState g):=by
    obtain ⟨_,_,reset,level,_,mem,ix,_⟩:=advance_spatial_level g
    refine ⟨level.trans (congrArg (·+1) v.height),reset,(ix _ (by decide)).trans v.dimension,(ix _ (by decide)).trans v.levels,
      (ix 31 (by decide)).symm ▸ v.grows,?_,fun z lo=>(congrFun mem z).trans (v.frozen z lo),?_,?_⟩
    · intro z kept;have out:=kept.2.2.2;exact (ix z (by simp at out ⊢;tauto)).trans (v.ix z kept)
    · intro z fit ex;apply (congrFun mem z).trans;apply v.outside z fit
      intro u ul i prev;apply ex u ul i;unfold featureEarlier at prev ⊢;omega
    · intro u ul i before;rw [mem];apply v.done u ul i;unfold featureEarlier at before ⊢;have:=i.isLt;omega
  obtain ⟨t,f,go,hf,fee,v⟩:=run_indexed_spatial_sweep rankCode k (T+1) I c.cost
    (fun _ _ _ _ v=>⟨v.height,v.rank,v.dimension,v.levels,v.grows,v.ix,v.frozen,v.outside,v.done⟩)
    (fun _ _ _ v=>⟨v.height,v.rank,v.dimension,v.levels⟩) step next a init
  exact ⟨t,f,go,hf,fee,v,fun h hl j=>v.done h hl j (Or.inl (by omega))⟩
end NLARootBatch.MomentGeometry
end
