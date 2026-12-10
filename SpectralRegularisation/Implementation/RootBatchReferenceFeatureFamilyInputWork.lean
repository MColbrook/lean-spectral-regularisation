module

public import SpectralRegularisation.Implementation.RootBatchReferenceBuildPublishedFeatureWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCachedWindowCopyWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialOccupiedBranchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode

structure FeatureFamily {n d r:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (U:Fin (n-d)→Fin r→ℂ)
    (s B E:ℕ) (a:MachineState):Prop where
  slab:a.indices 192300=B
  limit:a.indices 192301=E
  q:a.indices 192302=r*s
  dimension:a.indices 190490=n-d
  degrees:a.indices 190379=s
  rank:a.indices (savedLowRank side)=r
  nodeRoom:a.indices (savedLowRank side+3)+2*(n-d)≤B
  matrixRoom:a.indices (savedLowRank side+1)+2*((n-d)*r)≤B
  pole:∀ i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i
  mat:∀ (i:Fin (n-d)) (c:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+c.val)=U i c

def familyPorts (side:Bool):List ℕ:=[192300,192301,192302,190490,190379,savedLowRank side,savedLowRank side+1,savedLowRank side+3]

theorem FeatureFamily.copy {n d r s B E:ℕ} {side:Bool} {x:Fin (n-d)→ℂ} {U:Fin (n-d)→Fin r→ℂ}
    {a f:MachineState} (old:FeatureFamily side x U s B E a) (idx:∀ j,j∈familyPorts side → f.indices j=a.indices j)
    (pre:∀ z,z<B → f.memory z=a.memory z):FeatureFamily side x U s B E f:=by
  have h(j:ℕ)(ok:j=0 ∨ j=1 ∨ j=3):f.indices (savedLowRank side+j)=a.indices (savedLowRank side+j):=by
    apply idx;rcases ok with rfl|rfl|rfl <;> simp [familyPorts]
  refine ⟨(idx _ (by simp [familyPorts])).trans old.slab,(idx _ (by simp [familyPorts])).trans old.limit,
    (idx _ (by simp [familyPorts])).trans old.q,(idx _ (by simp [familyPorts])).trans old.dimension,
    (idx _ (by simp [familyPorts])).trans old.degrees,by simpa using (h 0 (by simp)).trans old.rank,
    by rw [h 3 (by simp)];exact old.nodeRoom,by rw [h 1 (by simp)];exact old.matrixRoom,?_,?_⟩
  · intro i;rw [h 3 (by simp),←old.pole i]
    apply read_complex_words <;> apply pre <;> have:=i.isLt <;> have:=old.nodeRoom <;> omega
  · intro i c;rw [h 1 (by simp),←old.mat i c]
    have high:=Nat.mul_le_mul_right r i.isLt;change (i.val+1)*r≤(n-d)*r at high;rw [Nat.add_mul,Nat.one_mul] at high
    apply read_complex_words <;> apply pre <;> have:=c.isLt <;> have:=old.matrixRoom <;> omega

theorem family_port_safe {side:Bool} {q:ℕ} (hit:q∈familyPorts side):publishedFeatureIxKept q ∧ q∉rankIndexChanges ∧ q≠190521 ∧ q≠190529:=by
  cases side <;> simp [familyPorts,savedLowRank] at hit <;> rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def guardedFeature (side:Bool):Program:=sequenceProgram prepareSpatialRank (spatialBranch (buildPublishedFeature side))
def markFeatureRank:List Assignment:=[.literal 190529 1,.add 190521 190521 190529]
def featureRankStep(side:Bool):Program:=sequenceProgram (guardedFeature side) (program markFeatureRank)
def featureRankIxKept(k:ℕ):Prop:=publishedFeatureIxKept k ∧ k∉rankIndexChanges ∧ k≠190521 ∧ k≠190529
def featureRankReKept(k:ℕ):Prop:=publishedFeatureReKept k ∧ k∉rankRealChanges
instance(k:ℕ):Decidable (featureRankIxKept k):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance(k:ℕ):Decidable (featureRankReKept k):=inferInstanceAs (Decidable (_ ∧ _))

theorem mark_feature_rank (a:MachineState):
    (run markFeatureRank a).indices 190521=a.indices 190521+1 ∧
    ∀ j,j≠190521 → j≠190529 → (run markFeatureRank a).indices j=a.indices j:=by
  constructor
  · simp [markFeatureRank,run,applyAssignment,destination,value]
  · intro j lo hi;simp [markFeatureRank,run,applyAssignment,destination,value,Function.update_apply,lo,hi]
end NLARootBatch.MomentGeometry
end
