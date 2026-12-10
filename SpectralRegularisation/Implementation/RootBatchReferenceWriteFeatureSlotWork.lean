module

public import SpectralRegularisation.Implementation.RootBatchReferencePrepareFeatureSlotWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMaterializeCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def writeFeatureSlot (side:Bool):Program:=sequenceProgram prepareSlabCenter
  (sequenceProgram (materializeCellFeatures side) (program finishFeatureSlab))
def slotIndexKept (q:ℕ):Prop:=srcIxKept q ∧ q∉featureSetupChanges ∧ q≠31 ∧ q≠192303 ∧ q≠192304
def slotRealKept (q:ℕ):Prop:=srcReKept q ∧ q∉[192304,190440,190441,190412,190413,190414,190442]
instance(q:ℕ):Decidable (slotIndexKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
instance(q:ℕ):Decidable (slotRealKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem write_feature_slot {n r h s:ℕ} (side:Bool) (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ) (xs:List (Fin n))
    (I:GridKey) (a:MachineState) (pc:a.pc=0) (count:a.indices 190483=xs.length)
    (terms:a.indices 190379=s) (rank:a.indices (savedLowRank side)=r)
    (source:StoredOrdinals xs (a.indices 190482) a.memory) (listRoom:a.indices 190482+xs.length≤a.indices 192300)
    (nodeRoom:a.indices (savedLowRank side+3)+2*n≤a.indices 192300) (matrixRoom:a.indices (savedLowRank side+1)+2*(n*r)≤a.indices 192300)
    (belongs:∀ i,i∈xs → sourceKey (cellWidth h) (x i)=I)
    (pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i)
    (mat:∀ (i:Fin n) (j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+j.val)=U i j)
    (radix:a.registers 190368=(2:ℝ)^h) (X:a.registers 190495=(I.1:ℝ)) (Y:a.registers 190496=(I.2:ℝ)):
    let B:=featureSlabSlot (a.indices 192300) (a.indices 190490) (a.indices 192302) (a.indices 190345) (a.indices 190521)
    ∃ t f,execute (writeFeatureSlot side) t a=some f ∧ Halted (writeFeatureSlot side) f ∧
      t≤xs.length*r*(14*s+11*Nat.clog 2 (n+1)+76)+39 ∧ f.indices 191100=B ∧ f.indices 31=a.indices 192301 ∧
      (∀ i (il:i<xs.length) (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory B ((i*r+c.val)*s+e.val)=cellFeature x U h I c e.val xs[i]) ∧
      (∀ z,z<B ∨ B+2*((xs.length*r)*s)≤z → f.memory z=a.memory z) ∧
      (∀ q,slotIndexKept q → f.indices q=a.indices q) ∧ ∀ q,slotRealKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨b,prep,hb,front,ctr,w,bm,bi,br⟩:=prepare_slab_center I h a pc radix X Y
  let e:={b with pc:=0}
  have ef:e.indices 31=B:=front
  have floors:a.indices 192300≤B:=Nat.le_add_right _ _
  have P(j:ℕ)(ok:j=0 ∨ j=1 ∨ j=3):e.indices (savedLowRank side+j)=a.indices (savedLowRank side+j):=by
    apply bi <;> rcases ok with rfl|rfl|rfl <;> cases side <;> decide
  have lbl:e.indices 190482=a.indices 190482:=bi 190482 (by decide) (by decide)
  obtain ⟨u,g,table,hg,uc,dst,_,rows,same,gi,gr⟩:=materialize_cell_features side x U xs I e rfl
    ((bi _ (by decide) (by decide)).trans count) ((bi _ (by decide) (by decide)).trans terms)
    (by simpa using (P 0 (by simp)).trans rank) (by rw [lbl,show e.memory=a.memory from bm];exact source)
    (by rw [lbl,ef];exact listRoom.trans floors) (by rw [P 3 (by simp),ef];exact nodeRoom.trans floors)
    (by rw [P 1 (by simp),ef];exact matrixRoom.trans floors) belongs
    (by intro i;rw [P 3 (by simp),show e.memory=a.memory from bm];exact pole i)
    (by intro i j;rw [P 1 (by simp),show e.memory=a.memory from bm];exact mat i j) ctr w
  rw [ef] at dst same
  rw [dst] at rows
  let z:={g with pc:=0}
  obtain ⟨done,hd,_⟩:=program_correct finishFeatureSlab z rfl
  obtain ⟨last,fi⟩:=finish_feature_slab z
  have endp:z.indices 192301=a.indices 192301:=(gi 192301 (by decide) (by decide)).trans (bi _ (by decide) (by decide))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb (execute_sequence _ _ _ _ _ _ _ table hg done),
    halted_sequence _ _ _ (halted_sequence _ _ _ hd),?_,(fi 191100 (by decide) (by decide)).trans dst,last.trans endp,?_,?_,?_,?_⟩
  · change 21+1+(u+1+2)≤_;omega
  · intro i il c e0;change NLAPolynomialDegree.readComplex (run finishFeatureSlab z).memory B _=_
    rw [run_memory];exact rows i il c e0
  · intro y safe;exact (congrFun (run_memory finishFeatureSlab z) y).trans ((same y safe).trans (congrFun bm y))
  · intro q ok;exact (fi q ok.2.2.1 ok.2.2.2.2).trans ((gi q ok.1 ok.2.1).trans (bi q ok.2.2.1 ok.2.2.2.1))
  · intro q ok;exact (congrFun (run_reals finishFeatureSlab z) q).trans ((gr q ok.1).trans (br q ok.2))
end NLARootBatch.MomentGeometry
end
