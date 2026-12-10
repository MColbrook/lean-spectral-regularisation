module

public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedFirstFeatureWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedSkipFeatureWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem executed_feature_rank {n d p floor top h base r s B E:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (U:Fin (n-d)→Fin r→ℂ)
    (j:Fin (n-d)) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0) (fam:FeatureFamily side x U s B E a)
    (ready:SpatialLevelReady x h base a) (jit:a.indices 190521=j.val) (front:a.indices 31=E)
    (windows:FirstCellRank x h j → PublishedWindow p floor (recordOf side a) top x h j R a.memory)
    (arena:top≤B) (head:recordOf side a+12≤top):
    let slot:=featureSlabSlot B (n-d) (r*s) h j.val
    ∃ t f, execute (featureRankStep side) t a=some f ∧ Halted (featureRankStep side) f ∧
      t≤featureRankPrice (n-d) top r s (occupiedDegree x h j) ∧ f.indices 31=E ∧ f.indices 190521=j.val+1 ∧
      (∀ (yes:FirstCellRank x h j) i (il:i<(windows yes).cols.length) (c:Fin r) (e:Fin s),
        NLAPolynomialDegree.readComplex f.memory slot ((i*r+c.val)*s+e.val)=cellFeature x U h (sortedRankCell x h j) c e.val (windows yes).cols[i]) ∧
      (∀ y,y<slot ∨ slot+2*((occupiedDegree x h j*r)*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,featureRankIxKept q → f.indices q=a.indices q) ∧ ∀ q,featureRankReKept q → f.registers q=a.registers q:=by
  classical
  intro slot
  have before:∃ v g,execute (guardedFeature side) v a=some g ∧ Halted (guardedFeature side) g ∧
      v+3≤featureRankPrice (n-d) top r s (occupiedDegree x h j) ∧ g.indices 31=E ∧
      (∀ (yes:FirstCellRank x h j) i (il:i<(windows yes).cols.length) (c:Fin r) (e:Fin s),
        NLAPolynomialDegree.readComplex g.memory slot ((i*r+c.val)*s+e.val)=cellFeature x U h (sortedRankCell x h j) c e.val (windows yes).cols[i]) ∧
      (∀ y,y<slot ∨ slot+2*((occupiedDegree x h j*r)*s)≤y → g.memory y=a.memory y) ∧
      (∀ q,publishedFeatureIxKept q → q∉rankIndexChanges → g.indices q=a.indices q) ∧
      ∀ q,publishedFeatureReKept q → q∉rankRealChanges → g.registers q=a.registers q:=by
    by_cases yes:FirstCellRank x h j
    · obtain ⟨v,g,go,hg,vc,fr,all,mem,idx,reals⟩:=bare_feature_first side x U j R a pc fam ready jit yes (windows yes) arena head
      refine ⟨v,g,go,hg,?_,fr,fun _ => all,mem,idx,reals⟩
      unfold featureRankPrice at vc ⊢
      omega
    · obtain ⟨v,g,go,hg,vc,mem,ix,reals⟩:=bare_feature_skip side x j a pc ready jit yes
      refine ⟨v,g,go,hg,?_,(ix 31 (by decide)).trans front,fun no=>False.elim (yes no),fun y _=>congrFun mem y,
        fun q _ keep=>ix q keep,fun q _ keep=>reals q keep⟩
      unfold featureRankPrice
      omega
  obtain ⟨v,g,go,hg,budget,limit,all,mem,ix,reals⟩:=before
  let a':MachineState:={g with pc:=0}
  obtain ⟨step,stop,_⟩:=program_correct markFeatureRank a' rfl
  have marks:=mark_feature_rank a'
  have ord:g.indices 190521=j.val:=(ix 190521 (by decide) (by decide)).trans jit
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg step,halted_sequence _ _ _ stop,?_,
    (marks.2 31 (by decide) (by decide)).trans limit,marks.1.trans (congrArg (·+1) ord),?_,?_,?_,?_⟩
  · change v+1+2≤_;omega
  · intro yes i il c e;exact all yes i il c e
  · intro y bounds;exact (congrFun (run_memory markFeatureRank a') y).trans (mem y bounds)
  · intro q keep;exact (marks.2 q keep.2.2.1 keep.2.2.2).trans (ix q keep.1 keep.2.1)
  · intro q keep;exact (congrFun (run_reals markFeatureRank a') q).trans (reals q keep.1 keep.2)
end NLARootBatch.MomentGeometry
end
