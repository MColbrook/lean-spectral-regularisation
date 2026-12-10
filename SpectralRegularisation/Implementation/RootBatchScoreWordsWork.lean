module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRatioWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsExecutionWork

@[expose] public section

/-! Read back the two squared operator norms and ordinary complex pairing
from the exact charged raw-statistics call on the selected resolvent vectors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree NLARootGeneralCandidate
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLAMatrixVectorNormBridge
  NLALocalIterationCandidateStatistics NLALocalIterationCandidateStatisticsData
  NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsExecution
open scoped Matrix.Norms.L2Operator

theorem statistics_readback {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (a b : MachineState) (dim : a.indices 0=n) (stat : Result a b)
    (x : ∀ i j : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i.val*n+j.val)=sourceRight D (z j) (pick.rc j) i 0)
    (y : ∀ i j : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 16) (i.val*n+j.val)=sourceLeft D (z i) (pick.lr i) 0 j)
    (i : Fin n) :
    NLAPolynomialDegree.readComplex b.memory (b.indices 15) i.val=((‖sourceRight D (z i) (pick.rc i)‖^2 : ℝ):ℂ) ∧
    NLAPolynomialDegree.readComplex b.memory (b.indices 16) i.val=((‖sourceLeft D (z i) (pick.lr i)‖^2 : ℝ):ℂ) ∧
    NLAPolynomialDegree.readComplex b.memory (b.indices 17) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i) := by
  subst n
  obtain ⟨ra,rb,rp,_,_⟩:=stat.values i
  have ar : columnSquare a i=‖sourceRight D (z i) (pick.rc i)‖^2 := by
    rw [column_operator_norm_eq_euclidean, EuclideanSpace.norm_sq_eq]
    unfold columnSquare
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.mul_comm (a.indices 0) k.val,x k i,← Complex.sq_norm] <;> rfl
  have br : rowSquare a i=‖sourceLeft D (z i) (pick.lr i)‖^2 := by
    rw [row_operator_norm_eq_euclidean, EuclideanSpace.norm_sq_eq]
    unfold rowSquare
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.mul_comm (a.indices 0) i.val,y i k,← Complex.sq_norm] <;> rfl
  refine ⟨ra.trans (congrArg Complex.ofReal ar),rb.trans (congrArg Complex.ofReal br),rp.trans ?_⟩
  unfold pairing sourcePairing
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_comm (a.indices 0) k.val,Nat.mul_comm (a.indices 0) i.val,x k i,y i k]

theorem statistics_call {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (a : MachineState) (dim : a.indices 0=n) (pc : a.pc=0)
    (Xlive : a.indices 15+2*(n*n)≤a.indices 31) (Ylive : a.indices 16+2*(n*n)≤a.indices 31)
    (x : ∀ i j : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i.val*n+j.val)=sourceRight D (z j) (pick.rc j) i 0)
    (y : ∀ i j : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 16) (i.val*n+j.val)=sourceLeft D (z i) (pick.lr i) 0 j) :
    ∃ t b,execute statisticsProgram t a=some b ∧ Halted statisticsProgram b ∧
      t≤clock n ∧ Result a b ∧ ∀ i : Fin n,
        NLAPolynomialDegree.readComplex b.memory (b.indices 15) i.val=((‖sourceRight D (z i) (pick.rc i)‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex b.memory (b.indices 16) i.val=((‖sourceLeft D (z i) (pick.lr i)‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex b.memory (b.indices 17) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i) := by
  obtain ⟨t,b,ex,h,_,hT,stat⟩:=statisticsProgram_correct a pc (dim ▸ Xlive) (dim ▸ Ylive)
  exact ⟨t,b,ex,h,dim ▸ hT,stat,statistics_readback D z pick a b dim stat x y⟩

end NLARootBatch
end
