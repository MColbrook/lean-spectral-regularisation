module

public import SpectralRegularisation.Implementation.RootBatchPairAllQueriesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLAGeneralRectangularProductWords
def pairArrayArgs:List Assignment:=[.literal 3 0,.literal 4 2,.add 187203 187183 3,.add 187205 113712 3,.add 187206 31 3,
  .add 140017 31 3,.mul 5 187200 4,.add 31 31 5,.literal 187207 0,.literal 187208 0,.literal 187210 1]
def publishedPairSum:=sequenceProgram (program pairArrayArgs) allPairQueries
structure AllPairArrays {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState):Prop where
  dim:a.indices 187200=n
  rightRank:a.indices 187201=r
  leftRank:a.indices 187202=s
  leftLive:a.indices 113712+2*(n*s)≤a.indices 31
  rightLive:a.indices 187183+2*(n*r)≤a.indices 31
  jetLive:a.indices 187204+2*(n*(s*r))≤a.indices 31
  left:∀ (i:Fin n) (α:Fin s),NLAPolynomialDegree.readComplex a.memory (a.indices 113712) (i.val*s+α.val)=
    (NLAResolventVectorAlgebra.leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) α
  right:∀ (i:Fin n) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187183) (i.val*r+β.val)=
    (NLAResolventVectorAlgebra.rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate β (pick.rc i)
  jet:∀ (i:Fin n) (α:Fin s) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187204) (i.val*(s*r)+(α.val*r+β.val))=
    NLAResolventVectorAlgebra.interactionDerivative D.eigenvals (z i) D.Q D.S α β
theorem pairing_port_through_queries {a f:MachineState} {t:ℕ} (go:execute allPairQueries t a=some f):f.indices 140017=a.indices 140017:=by
  apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
theorem publish_every_pairing {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} (a:MachineState) (pc:a.pc=0)
    (A:AllPairArrays D z pick a):∃ t f,execute publishedPairSum t a=some f ∧ Halted publishedPairSum f ∧
      t≤n*queryTariff r s+13 ∧ f.indices 140017=a.indices 31 ∧ f.indices 31=a.indices 31+2*n ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  let c:={run pairArrayArgs a with pc:=0}
  obtain ⟨head,hs,_⟩:=program_correct pairArrayArgs a pc
  have saved:c.indices 140017=a.indices 31 ∧ c.indices 187206=a.indices 31 ∧ c.indices 31=a.indices 31+2*n ∧
      c.indices 187207=0 ∧ c.indices 187208=0 ∧ c.indices 187200=n ∧ c.indices 187210=1:=by
    simp [c,pairArrayArgs,run,applyAssignment,destination,value,A.dim,Nat.mul_comm]
  obtain ⟨ptr,base,top,zero,start,dim,one⟩:=saved
  have args:PairTableScene D z pick c:=by
    constructor <;> simp [c,pairArrayArgs,run,applyAssignment,destination,value,A.dim,A.rightRank,A.leftRank,
      A.leftLive,A.rightLive,A.jetLive,A.left,A.right,A.jet] <;> first | exact A.left | exact A.right | exact A.jet | omega
  obtain ⟨v,b,go,hb,clock,word,front,out,keep⟩:=evaluate_all_pair_queries c rfl args zero start dim one
  have reported:b.indices 140017=a.indices 31:=(pairing_port_through_queries go).trans ptr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ head hs go,halted_sequence _ _ _ hb,by change 11+1+v≤_;omega,reported,front.trans top,?_,?_⟩
  · intro i;change NLAPolynomialDegree.readComplex b.memory (b.indices 140017) i.val=_
    rw [reported,←base];exact word i
  · intro x hx;exact (keep x (base.symm ▸ hx)).trans (congrFun (run_memory pairArrayArgs a) x)
end NLARootBatch.Pairing
end
