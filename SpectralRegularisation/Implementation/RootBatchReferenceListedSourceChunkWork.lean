module

public import SpectralRegularisation.Implementation.RootBatchReferencePrepareListedFeatureWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def listedSourceChunk (left:Bool):Program:=sequenceProgram prepareListedFeature
  (sequenceProgram (streamSavedTaylor left false) advanceFeaturePosition)

def srcIxKept (q:ℕ):Prop:=featurePrepKept q ∧ q∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458] ∧
  q∉termIndexChanges ∧ q∉[191111,191112,180012,181220,183048,191103,191102]
instance (q:ℕ):Decidable (srcIxKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def srcReKept (q:ℕ):Prop:=4≤q ∧ q∉[190401,190402,190410,190411,190419,190403,190404] ∧ q∉termRealChanges
instance (q:ℕ):Decidable (srcReKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem listed_source_chunk {n r h s:ℕ} (left:Bool) (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ) (xs:List (Fin n))
    (I:GridKey) (a:MachineState) (pc:a.pc=0) (words:StoredOrdinals xs (a.indices 190482) a.memory)
    (row:a.indices 191102<xs.length) (col:a.indices 191103<r) (rank:a.indices (savedLowRank left)=r)
    (widthR:a.indices 191106=r) (terms:a.indices 191105=s)
    (belongs:∀ i,i∈xs → sourceKey (cellWidth h) (x i)=I)
    (pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+3)) i.val=x i)
    (mat:∀ (i:Fin n) (j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+1)) (i.val*r+j.val)=U i j)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    let i:=xs[a.indices 191102]
    let c:Fin r:=⟨a.indices 191103,col⟩
    let B:=a.indices 191100+2*(a.indices 181220*s)
    ∃ t f,execute (listedSourceChunk left) t a=some f ∧ Halted (listedSourceChunk left) f ∧
      t≤14*s+11*Nat.clog 2 (n+1)+74 ∧
      (∀ e,e<s → NLAPolynomialDegree.readComplex f.memory B e=cellFeature x U h I c e i) ∧
      (∀ z,z<B ∨ B+2*s≤z → f.memory z=a.memory z) ∧
      f.indices 191102*r+f.indices 191103=a.indices 191102*r+a.indices 191103+1 ∧ f.indices 191103<r ∧
      f.indices 180012=a.indices 180012 ∧ f.indices 181220=a.indices 181220 ∧ f.indices 183048=a.indices 183048 ∧
      (∀ q,srcIxKept q → f.indices q=a.indices q) ∧ ∀ q,srcReKept q → f.registers q=a.registers q:=by
  intro i c B
  obtain ⟨u,b,prep,hb,uc,sn,sj,s1,pos,idx,amount,out,bm,bi,br⟩:=prepare_listed_feature xs a pc words row
  let e:={b with pc:=0}
  have rp(offset:ℕ)(o:offset=0 ∨ offset=1 ∨ offset=3):
      e.indices (savedLowRank left+offset)=a.indices (savedLowRank left+offset):=by
    apply bi;rcases o with rfl|rfl|rfl <;> cases left <;> decide
  have er:e.indices (savedLowRank left)=r:=by simpa using (rp 0 (Or.inl rfl)).trans rank
  have ep:NLAPolynomialDegree.readComplex e.memory (e.indices (savedLowRank left+3)) i.val=x i:=by
    rw [rp 3 (by simp),show e.memory=a.memory from bm];exact pole i
  have ev:NLAPolynomialDegree.readComplex e.memory (e.indices (savedLowRank left+1)) (i.val*r+c.val)=U i c:=by
    rw [rp 1 (by simp),show e.memory=a.memory from bm];exact mat i c
  have ec:cellCenterAt e=cellCenter (cellWidth h) I:=by rw [←center];apply Complex.ext <;> first | exact br 190412 (by decide) | exact br 190413 (by decide)
  have ob:e.indices 190405=B:=by change b.indices 190405=_;simpa [B,terms] using out
  obtain ⟨v,g,stream,hg,vc,data,frame,gi,gr⟩:=stream_saved_source_frame left x U i c h s I e rfl pos idx er ep ev (amount.trans terms)
    (belongs i (List.getElem_mem row)) ec ((br _ (by decide)).trans width)
  rw [ob] at data frame
  let z:={g with pc:=0}
  have stable(q:ℕ)(ok:q∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458])(safe:q∉termIndexChanges):
      z.indices q=e.indices q:=gi q ok safe
  have k:z.indices 191106=r:=(stable _ (by decide) (by decide)).trans ((bi _ (by decide)).trans widthR)
  have ro:z.indices 191102=a.indices 191102:=(stable _ (by decide) (by decide)).trans (bi _ (by decide))
  have co:z.indices 191103=a.indices 191103:=(stable _ (by decide) (by decide)).trans (bi _ (by decide))
  obtain ⟨w,f,step,hf,wc,linear,fit,n',j',one,fm,fr,fi⟩:=advance_feature_position z rfl (by rw [k,co];exact col)
  rw [k,co,ro] at linear;rw [k] at fit
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb (execute_sequence _ _ _ _ _ _ _ stream hg step),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,linear,fit,
    n'.trans ((stable _ (by decide) (by decide)).trans sn),j'.trans ((stable _ (by decide) (by decide)).trans sj),
    one.trans ((stable _ (by decide) (by decide)).trans s1),?_,?_⟩
  · change u+1+(v+1+w)≤_;omega
  · intro j ok;change NLAPolynomialDegree.readComplex f.memory B j=_;rw [fm];exact data j ok
  · intro y outside;exact (congrFun fm y).trans ((frame y outside).trans (congrFun bm y))
  · intro q ok;exact (fi q ok.2.2.2).trans ((stable q ok.2.1 ok.2.2.1).trans (bi q ok.1))
  · intro q ok;exact (congrFun fr q).trans ((gr q ok.2.1 ok.2.2).trans (br q ok.1))
end NLARootBatch.MomentGeometry
end
