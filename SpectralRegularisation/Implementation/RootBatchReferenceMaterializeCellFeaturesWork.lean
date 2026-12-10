module

public import SpectralRegularisation.Implementation.RootBatchReferenceRunListedFeaturesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllocateFeatureTableWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def materializeCellFeatures (side:Bool):Program:=
  sequenceProgram (program (allocateFeatureTable side)) (countedGroups (listedSourceChunk side))

theorem materialize_cell_features {n r h s:ℕ} (side:Bool) (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ)
    (xs:List (Fin n)) (I:GridKey) (a:MachineState) (pc:a.pc=0) (count:a.indices 190483=xs.length)
    (terms:a.indices 190379=s) (rank:a.indices (savedLowRank side)=r)
    (source:StoredOrdinals xs (a.indices 190482) a.memory) (listRoom:a.indices 190482+xs.length≤a.indices 31)
    (nodeRoom:a.indices (savedLowRank side+3)+2*n≤a.indices 31) (matrixRoom:a.indices (savedLowRank side+1)+2*(n*r)≤a.indices 31)
    (belongs:∀ i,i∈xs → sourceKey (cellWidth h) (x i)=I)
    (pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i)
    (mat:∀ (i:Fin n) (c:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+c.val)=U i c)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    ∃ t f,execute (materializeCellFeatures side) t a=some f ∧ Halted (materializeCellFeatures side) f ∧
      t≤xs.length*r*(14*s+11*Nat.clog 2 (n+1)+76)+14 ∧
      f.indices 191100=a.indices 31 ∧ f.indices 31=a.indices 31+2*((xs.length*r)*s) ∧
      (∀ i (il:i<xs.length) (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory (f.indices 191100) ((i*r+c.val)*s+e.val)=cellFeature x U h I c e.val xs[i]) ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+2*((xs.length*r)*s)≤z → f.memory z=a.memory z) ∧
      (∀ q,srcIxKept q → q∉featureSetupChanges → f.indices q=a.indices q) ∧ ∀ q,srcReKept q → f.registers q=a.registers q:=by
  obtain ⟨first,hf,_⟩:=program_correct (allocateFeatureTable side) a pc
  let b:={run (allocateFeatureTable side) a with pc:=0}
  obtain ⟨row,col,ptr,cols,ss,num,front,fi⟩:=allocate_feature_table side a
  rw [rank] at cols;rw [count,rank] at num;rw [count,rank,terms] at front
  have bank(j:ℕ)(nj:j=0 ∨ j=1 ∨ j=3):b.indices (savedLowRank side+j)=a.indices (savedLowRank side+j):=by
    apply fi;rcases nj with rfl|rfl|rfl <;> cases side <;> decide
  have lbl:b.indices 190482=a.indices 190482:=fi 190482 (by decide)
  have bm:b.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,go,hg,tc,read,frame,ix,rx⟩:=run_listed_features side x U xs I b rfl num row col ptr cols (ss.trans terms)
    (by simpa using (bank 0 (by simp)).trans rank) (by rw [lbl,bm];exact source) (by rwa [lbl]) (by rwa [bank 3 (by simp)])
    (by rwa [bank 1 (by simp)]) belongs (by intro i;rw [bank 3 (by simp),bm];exact pole i)
    (by intro i j;rw [bank 1 (by simp),bm];exact mat i j) center width
  have dst:f.indices 191100=a.indices 31:=(ix _ (by decide)).trans ptr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hf go,halted_sequence _ _ _ hg,?_,dst,(ix _ (by decide)).trans front,?_,
    fun z ok=>(frame z ok).trans (congrFun bm z),fun j keep safe=>(ix j keep).trans (fi j safe),fun j keep=>(rx j keep).trans (congrFun (run_reals (allocateFeatureTable side) a) j)⟩
  · change 9+1+t≤_;omega
  · intro i il c e;change NLAPolynomialDegree.readComplex f.memory (f.indices 191100) _=_
    rw [dst];exact read i il c e
end NLARootBatch.MomentGeometry
end
