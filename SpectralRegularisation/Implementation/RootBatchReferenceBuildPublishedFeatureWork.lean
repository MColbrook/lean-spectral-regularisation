module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishedFeatureListWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWriteFeatureSlotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

def buildPublishedFeature (side:Bool):Program:=sequenceProgram (fetchFeatureLabels side) (writeFeatureSlot side)
def publishedFeatureIxKept(q:ℕ):Prop:=featureLabelsKept q ∧ slotIndexKept q
def publishedFeatureReKept(q:ℕ):Prop:=4≤q ∧ slotRealKept q
instance(q:ℕ):Decidable (publishedFeatureIxKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (publishedFeatureReKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem build_published_feature {n d p floor top h r s:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (U:Fin (n-d)→Fin r→ℂ)
    (j:Fin (n-d)) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0)
    (win:PublishedWindow p floor (recordOf side a) top x h j R a.memory) (arena:top≤a.indices 192300)
    (level:a.indices 190345=h) (rankId:a.indices 190521=j.val) (dim:a.indices 190490=n-d) (qword:a.indices 192302=r*s)
    (terms:a.indices 190379=s) (rank:a.indices (savedLowRank side)=r)
    (nodeRoom:a.indices (savedLowRank side+3)+2*(n-d)≤a.indices 192300)
    (matrixRoom:a.indices (savedLowRank side+1)+2*((n-d)*r)≤a.indices 192300)
    (pole:∀ i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i)
    (mat:∀ (i:Fin (n-d)) (c:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+c.val)=U i c)
    (radix:a.registers 190368=(2:ℝ)^h)
    (X:a.registers 190495=((sortedRankCell x h j).1:ℝ)) (Y:a.registers 190496=((sortedRankCell x h j).2:ℝ)):
    let B:=featureSlabSlot (a.indices 192300) (n-d) (r*s) h j.val
    ∃ t f,execute (buildPublishedFeature side) t a=some f ∧ Halted (buildPublishedFeature side) f ∧
      t≤win.cols.length*r*(14*s+11*Nat.clog 2 (n-d+1)+76)+88+11*Nat.clog 2 (win.colPtr+1)+11*Nat.clog 2 (win.cols.length+1) ∧
      f.indices 191100=B ∧ f.indices 31=a.indices 192301 ∧
      (∀ i (il:i<win.cols.length) (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory B ((i*r+c.val)*s+e.val)=
        cellFeature x U h (sortedRankCell x h j) c e.val win.cols[i]) ∧
      (∀ y,y<B ∨ B+2*((win.cols.length*r)*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,publishedFeatureIxKept q → f.indices q=a.indices q) ∧ ∀ q,publishedFeatureReKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨t,b,get,hb,tc,col,ct,bm,bi,br⟩:=fetch_feature_labels side x j R a pc win
  let e:={b with pc:=0}
  have bd:e.indices 192300=a.indices 192300:=bi _ (by decide)
  have P(k:ℕ)(ok:k=0 ∨ k=1 ∨ k=3):e.indices (savedLowRank side+k)=a.indices (savedLowRank side+k):=by
    apply bi;rcases ok with rfl|rfl|rfl <;> cases side <;> decide
  have mem:e.memory=a.memory:=bm
  have ptr:e.indices 190482=win.colPtr:=col
  obtain ⟨v,f,build,hf,vc,table,front,rows,clean,fi,fr⟩:=write_feature_slot side x U win.cols (sortedRankCell x h j) e rfl ct
    ((bi _ (by decide)).trans terms) (by simpa using (P 0 (by simp)).trans rank)
    (by rw [ptr,mem];exact win.colWords) (by rw [ptr,bd];exact win.packed.colLive.trans arena)
    (by rwa [P 3 (by simp),bd]) (by rwa [P 1 (by simp),bd]) (fun i inside=>(win.colKeys i).mp inside)
    (by intro i;rw [P 3 (by simp),mem];exact pole i) (by intro i c;rw [P 1 (by simp),mem];exact mat i c)
    ((br _ (by decide)).trans radix) ((br _ (by decide)).trans X) ((br _ (by decide)).trans Y)
  have loc:featureSlabSlot (e.indices 192300) (e.indices 190490) (e.indices 192302) (e.indices 190345) (e.indices 190521)=B:=by
    change featureSlabSlot (b.indices _) (b.indices _) (b.indices _) (b.indices _) (b.indices _)=_
    rw [bi 192300 (by decide),bi 190490 (by decide),bi 192302 (by decide),bi 190345 (by decide),bi 190521 (by decide),dim,qword,level,rankId]
  rw [loc] at rows table clean
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ get hb build,halted_sequence _ _ _ hf,by omega,table,
    front.trans (bi _ (by decide)),rows,fun y ok=>(clean y ok).trans (congrFun bm y),
    fun q keep=>(fi q keep.2).trans (bi q keep.1),fun q keep=>(fr q keep.2).trans (br q keep.1)⟩
end NLARootBatch.MomentGeometry
end
