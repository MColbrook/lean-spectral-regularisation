module

public import SpectralRegularisation.Implementation.RootBatchPairProductStageWork
public import SpectralRegularisation.Implementation.RootBatchPairContractionValueWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy NLAResolventVectorAlgebra
  NLAResolventVectorDerivatives NLARootGeneralCandidate NLABalancedRecoveryStageSequence NLAGeneralRectangularProductWords
def bothProducts:=sequenceProgram (productStage false) (productStage true)
theorem both_product_stages {n r s:ℕ} (D:SourceData n r s) (z:ℂ) (rc:Fin r) (lc:Fin s) (a:MachineState) (pc:a.pc=0)
    (rnk:a.indices 187201=r) (lnk:a.indices 187202=s)
    (ll:a.indices 187213+2*s≤a.indices 187220) (jl:a.indices 187214+2*s*r≤a.indices 187220)
    (rl:a.indices 187215+2*r≤a.indices 187220) (work:a.indices 187220+2*r≤a.indices 187221)
    (L:∀ α:Fin s,NLAPolynomialDegree.readComplex a.memory (a.indices 187213) α.val=(leftSmall D.eigenvals z D.Q D.F D.S).adjugate lc α)
    (J:∀ (α:Fin s) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187214) (α.val*r+β.val)=interactionDerivative D.eigenvals z D.Q D.S α β)
    (R:∀ β:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices 187215) β.val=(rightSmall D.eigenvals z D.Q D.F D.S).adjugate β rc):
    ∃ t f,execute bothProducts t a=some f ∧ Halted bothProducts f ∧ t≤100*(r+1)*(s+1) ∧
      -NLAPolynomialDegree.readComplex f.memory (a.indices 187221) 0=sourcePairing D z rc lc ∧
      (∀ x,x<a.indices 187220 → f.memory x=a.memory x) ∧
      (∀ k,47200≤k → f.indices k=a.indices k) ∧ ∀ k,8≤k → f.registers k=a.registers k:=by
  obtain ⟨b,e1,h1,first,old1,ix1,rr1⟩:=product_stage false a pc (by simpa [productLeft,innerSize,productDest,lnk] using ll)
    (by simpa [productRight,innerSize,productDest,outputSize,lnk,rnk] using jl)
  let c:={b with pc:=0}
  have rk:c.indices 187201=r:=(ix1 _ (by decide)).trans rnk
  have tmp:c.indices 187220=a.indices 187220:=ix1 _ (by decide)
  have rhs:c.indices 187215=a.indices 187215:=ix1 _ (by decide)
  have dst:c.indices 187221=a.indices 187221:=ix1 _ (by decide)
  have safe:productLeft true c+2*innerSize true c≤productDest true c:=by simpa [productLeft,productDest,innerSize,tmp,rk,dst] using work
  have safe':productRight true c+2*innerSize true c*outputSize true c≤productDest true c:=by
    simp [productRight,innerSize,outputSize,productDest,rhs,rk,dst];omega
  obtain ⟨f,e2,h2,last,old2,ix2,rr2⟩:=product_stage true c rfl safe safe'
  have saved (β:Fin r):NLAPolynomialDegree.readComplex c.memory (a.indices 187215) β.val=(rightSmall D.eigenvals z D.Q D.F D.S).adjugate β rc:=by
    apply Eq.trans _ (R β);apply NLAGeneralRectangularProductWords.read_prefix _ _ (a.indices 187220) _ _ (fun x hx=>old1 x (Or.inl hx));omega
  have part (β:Fin r):NLAPolynomialDegree.readComplex c.memory (a.indices 187220) β.val=entryValue a.memory r s (a.indices 187213) (a.indices 187214) 0 β.val:=by
    exact (by simpa [c,productDest,outputSize,innerSize,productLeft,productRight,rnk,lnk] using first β.val (by simpa [outputSize,rnk] using β.isLt))
  have v:=contracted_value D z rc lc a.memory c.memory _ _ _ _ L J saved part
  have val:=last 0 (show 0<outputSize true c by simp [outputSize])
  simp [outputSize,innerSize,productDest,productLeft,productRight,tmp,rhs,dst,rk] at val
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e1 h1 e2,halted_sequence _ _ _ h2,?_,?_,?_,
    fun k hk=>(ix2 k hk).trans (ix1 k hk),fun k hk=>(rr2 k hk).trans (rr1 k hk)⟩
  · change 8+NLAGeneralRectangularProductProgram.clock 1 (outputSize false a) (innerSize false a)+1+
      (8+NLAGeneralRectangularProductProgram.clock 1 (outputSize true c) (innerSize true c))≤_
    simp [outputSize,innerSize,NLAGeneralRectangularProductProgram.clock,rk,rnk,lnk];nlinarith only [Nat.zero_le (r*s),Nat.zero_le r,Nat.zero_le s]
  · change -NLAPolynomialDegree.readComplex f.memory (a.indices 187221) 0=_
    exact (congrArg Neg.neg val).trans v
  · intro x hx;exact (old2 x (Or.inl (by change x<c.indices 187221;rw [dst];omega))).trans (old1 x (Or.inl hx))
end NLARootBatch.Pairing
end
