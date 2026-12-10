module

public import SpectralRegularisation.Implementation.RootBatchGatherNormalizeMatchedTargetWork
public import SpectralRegularisation.Implementation.RootBatchStoredNormalizedTargetActionsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAlgebra NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
def orientedAdjugateWord {n r s:ℕ} (side:Bool) (D:SourceData n r s) (z:ℂ) (j:Fin r) (l:Fin s) (k:ℕ):ℂ:=
  if side then (if h:k<s then star ((leftSmall D.eigenvals z D.Q D.F D.S).adjugate l ⟨k,h⟩) else 0)
  else (if h:k<r then (rightSmall D.eigenvals z D.Q D.F D.S).adjugate ⟨k,h⟩ j else 0)
theorem genuine_normalized_cofactor {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (h:ℕ) (H:D.H≤(2:ℝ)^h) (side:Bool)
    (a:MachineState) (pc:a.pc=0) (label:a.indices 184200=i.val) (dim:a.indices 177003=n)
    (R:∀ k:Fin r,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i))
    (L:∀ k:Fin s,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k):
    let w:=if side then s else r
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    a.indices 143000=w → a.indices 140=h*(8*n)+2 →
    cofactorGatherOrigin a side+w*(2*cofactorGatherStride a side)≤cofactorGatherDest a side →
    cofactorGatherDest a side+2*w≤a.indices 125 → a.indices 125≤a.indices 31 → a.indices 132699<cofactorGatherDest a side →
    19*V^2/20≤a.memory (a.indices 132699) → a.memory (a.indices 132699)≤21*V^2/20 →
    ∃ t f P,execute (gatherNormalizedTarget side) t a=some f ∧ Halted (gatherNormalizedTarget side) f ∧
      t≤56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+149 ∧ f.registers 132605=P ∧ isBinaryScale P ∧
      0<P ∧ V/P≤2 ∧ P≤4*N ∧
      (∀ k<w,NLAPolynomialDegree.readComplex f.memory (cofactorGatherDest a side) k=
        orientedAdjugateWord side D (z i) (pick.rc i) (pick.lr i) k/(P:ℂ)) ∧
      ∀ x,x<a.indices 125 → (x<cofactorGatherDest a side ∨ cofactorGatherDest a side+2*w≤x) → f.memory x=a.memory x:=by
  intro w N V wd exp sep span live cell lo hi
  obtain ⟨t,f,P,go,hh,cost,read,dy,pos,bnd,upper,words,mem⟩:=
    gather_and_normalize_target D z pick i near h H side w a pc label wd dim exp sep span live cell lo hi
  refine ⟨t,f,P,go,hh,cost,read,dy,pos,bnd,upper,?_,mem⟩
  intro k hk;rw [words k hk]
  congr 1
  cases side
  · change k<r at hk
    simpa [orientedCompact,cofactorMatrixPort,cofactorGatherCoordinate,orientedAdjugateWord,hk,w,rawMatrix] using R ⟨k,hk⟩
  · change k<s at hk
    have eq:=congrArg star (L ⟨k,hk⟩)
    simpa [orientedCompact,cofactorMatrixPort,cofactorGatherCoordinate,orientedAdjugateWord,hk,w,rawMatrix] using eq
end NLARootBatch.Packed
end
