module

public import SpectralRegularisation.Implementation.RootBatchCaptureCofactorPairWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLAFFTClientResolventStoredSourceData
  NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.FactoredPerturbation NLAFFTClientCauchyDenseCanonicalData NLAGeneralRectangularProductWords
structure CallSource {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (a:MachineState):Prop where
  order:a.indices 187200=n
  right:a.indices 187201=r
  left:a.indices 187202=s
  lambda:a.indices 187170+2*n≤a.indices 31
  q:a.indices 187171+2*(n*r)≤a.indices 31
  f:a.indices 187173+2*(r*s)≤a.indices 31
  sh:a.indices 187172+2*(s*n)≤a.indices 31
  queries:a.indices 113707+2*n≤a.indices 31
  words:SourceWords D (a.indices 187170) (a.indices 187171) (a.indices 187173) (a.indices 187172) a.memory
  target:vectorWords n a.memory (a.indices 113707)=z
def callSourcePorts:List ℕ:=[187200,187201,187202,187170,187171,187173,187172,113707]
theorem CallSource.move {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {a b:MachineState} (source:CallSource D z a)
    (idx:∀ k,k∈callSourcePorts → b.indices k=a.indices k) (up:a.indices 31≤b.indices 31)
    (mem:∀ x,x<a.indices 31 → b.memory x=a.memory x):CallSource D z b:=by
  have poleEq:=idx 187170 (by decide);have qp:=idx 187171 (by decide);have fp:=idx 187173 (by decide);have sh:=idx 187172 (by decide)
  have zp:=idx 113707 (by decide)
  refine ⟨(idx _ (by decide)).trans source.order,(idx _ (by decide)).trans source.right,(idx _ (by decide)).trans source.left,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [poleEq];exact source.lambda.trans up
  · rw [qp];exact source.q.trans up
  · rw [fp];exact source.f.trans up
  · rw [sh];exact source.sh.trans up
  · rw [zp];exact source.queries.trans up
  · rw [poleEq,qp,fp,sh];constructor
    · funext i;exact (read_prefix _ _ _ _ _ mem (by have:=source.lambda;have:=i.isLt;omega)).trans (congrFun source.words.eigenvalues i)
    · funext i j;apply Eq.trans _ (Q_word D _ _ _ _ _ source.words i j)
      apply read_prefix _ _ _ _ _ mem;exact (left_end _ n r _ _ i.isLt j.isLt).trans (by simpa [Nat.mul_assoc] using source.q)
    · funext i j;apply Eq.trans _ (F_word D _ _ _ _ _ source.words i j)
      apply read_prefix _ _ _ _ _ mem;exact (left_end _ r s _ _ i.isLt j.isLt).trans (by simpa [Nat.mul_assoc] using source.f)
    · funext i j;apply Eq.trans _ (SH_word D _ _ _ _ _ source.words i j)
      apply read_prefix _ _ _ _ _ mem;exact (left_end _ s n _ _ i.isLt j.isLt).trans (by simpa [Nat.mul_assoc] using source.sh)
  · rw [zp];funext i;exact (read_prefix _ _ _ _ _ mem (by have:=source.queries;have:=i.isLt;omega)).trans (congrFun source.target i)
theorem CallSource.original {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {a:MachineState} (src:CallSource D z a):OriginalCauchyArrays D z a:=
  ⟨src.order,src.right,src.left,src.lambda,src.q,src.sh,src.queries,fun i=>eigenvalue_word D _ _ _ _ _ src.words i,
    fun i j=>Q_word D _ _ _ _ _ src.words i j,fun i j=>SH_word D _ _ _ _ _ src.words i j,fun i=>congrFun src.target i⟩
end NLARootBatch.Pairing
end
