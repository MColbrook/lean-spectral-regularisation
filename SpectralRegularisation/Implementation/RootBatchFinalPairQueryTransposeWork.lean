module

public import SpectralRegularisation.Implementation.RootBatchPublishAllPairingWordsWork
public import SpectralRegularisation.Implementation.RootBatchPairTransposeSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAlgebra NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAGeneralRectangularProductWords
structure PairInputsAfterJet {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState):Prop where
  order:a.indices 187200=n
  rankR:a.indices 187201=r
  rankL:a.indices 187202=s
  leftLive:a.indices 113712+2*(n*s)≤a.indices 31
  rightLive:a.indices 113711+2*(r*n)≤a.indices 31
  jetLive:a.indices 16+2*(n*(s*r))≤a.indices 31
  left:∀ (i:Fin n) (α:Fin s),NLAPolynomialDegree.readComplex a.memory (a.indices 113712) (i.val*s+α.val)=
    (leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) α
  right:∀ (β:Fin r) (i:Fin n),NLAPolynomialDegree.readComplex a.memory (a.indices 113711) (β.val*n+i.val)=
    (rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate β (pick.rc i)
  jet:∀ (i:Fin n) (α:Fin s) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 16) ((s*r)*i.val+(α.val*r+β.val))=
    interactionDerivative D.eigenvals (z i) D.Q D.S α β
def finalTransposeRoute:List Assignment:=[.literal 3 0,.add 187180 187201 3,.add 187181 187200 3,.add 187182 113711 3,.add 187204 16 3]
def transposeRightRows:=sequenceProgram (program finalTransposeRoute) transposeAtFront
theorem prepare_final_query_rows {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} (a:MachineState) (pc:a.pc=0) (A:PairInputsAfterJet D z pick a):
    ∃ t f,execute transposeRightRows t a=some f ∧ Halted transposeRightRows f ∧ t≤21*(r*n+n+1)+18 ∧
      AllPairArrays D z pick f ∧ a.indices 31≤f.indices 31 ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  let c:={run finalTransposeRoute a with pc:=0}
  obtain ⟨set,sh,_⟩:=program_correct finalTransposeRoute a pc
  have ports:c.indices 187180=r ∧ c.indices 187181=n ∧ c.indices 187182=a.indices 113711 ∧
      c.indices 187204=a.indices 16 ∧ c.indices 31=a.indices 31:=by simp [c,finalTransposeRoute,run,applyAssignment,destination,value,A.rankR,A.order]
  have mem:c.memory=a.memory:=run_memory _ _
  obtain ⟨v,b,go,stop,time,ptr,front,words,old,hi,_⟩:=transpose_at_front r n (a.indices 113711) c rfl ports.1 ports.2.1 ports.2.2.1
    (by rw [ports.2.2.2.2];simpa [Nat.mul_assoc] using A.rightLive)
  have high (k:ℕ) (good:k∈[187200,187201,187202,113712]):b.indices k=a.indices k:=by
    apply (hi k (by simp only [List.mem_cons,List.not_mem_nil,or_false] at good;omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at good;omega)).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at good
    rcases good with t|t|t|t <;> subst k <;> simp [c,finalTransposeRoute,run,applyAssignment,destination,value]
  have jet:b.indices 187204=a.indices 16:=(hi _ (by decide) (by decide)).trans ports.2.2.2.1
  rw [ports.2.2.2.2] at ptr front
  have grow:a.indices 31≤b.indices 31:=by rw [front];omega
  have prefixWords (x:ℕ) (hx:x<a.indices 31):b.memory x=a.memory x:=(old x (ports.2.2.2.2.symm ▸ hx)).trans (congrFun mem x)
  have arrays:AllPairArrays D z pick b:=by
    refine ⟨(high _ (by decide)).trans A.order,(high _ (by decide)).trans A.rankR,(high _ (by decide)).trans A.rankL,?_,?_,?_,?_,?_,?_⟩
    · rw [high _ (by decide)];exact A.leftLive.trans grow
    · rw [ptr,front];exact le_of_eq (by ring)
    · rw [jet];exact A.jetLive.trans grow
    · intro i α;rw [high 113712 (by decide)];apply Eq.trans _ (A.left i α);apply read_prefix _ _ _ _ _ prefixWords
      exact (left_end _ n s i.val α.val i.isLt α.isLt).trans (by simpa [Nat.mul_assoc] using A.leftLive)
    · intro i β;rw [ptr];rw [Nat.mul_comm i.val r]
      have v:=words β.val β.isLt i.val i.isLt
      rw [ports.2.2.2.2,mem,Nat.mul_comm n β.val] at v;exact v.trans (A.right β i)
    · intro i α β;rw [jet,Nat.mul_comm i.val (s*r)];apply Eq.trans _ (A.jet i α β);apply read_prefix _ _ _ _ _ prefixWords
      have inside:α.val*r+β.val<s*r:=by simpa [Nat.mul_comm s r] using NLALocalIterationCauchyMatrixLayout.entry_lt r s α.val β.val α.isLt β.isLt
      have span:=left_end (a.indices 16) n (s*r) i.val (α.val*r+β.val) i.isLt inside
      rw [Nat.mul_comm i.val (s*r)] at span
      exact span.trans (by simpa [Nat.mul_assoc] using A.jetLive)
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ set sh go,halted_sequence _ _ _ stop,by change 5+1+v≤_;omega,
    ⟨arrays.dim,arrays.rightRank,arrays.leftRank,arrays.leftLive,arrays.rightLive,arrays.jetLive,arrays.left,arrays.right,arrays.jet⟩,grow,prefixWords⟩
end NLARootBatch.Pairing
end
