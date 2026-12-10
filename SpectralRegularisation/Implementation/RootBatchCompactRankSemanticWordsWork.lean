module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutLengthsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLAGeneralRectangularProductWords NLARootBatch.Gather
 NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLARootBatch.ExactHead
structure Transferred (a b : MachineState) (port size : ℕ) : Prop where
  live : b.indices port+size ≤ b.indices 31
  data : ∀ i, i<size → b.memory (b.indices port+i)=a.memory (a.indices port+i)

theorem Transferred.read {a b k size} (h : Transferred a b k size) {i : ℕ} (limit : 2*i+1<size) :
    NLAPolynomialDegree.readComplex b.memory (b.indices k) i=NLAPolynomialDegree.readComplex a.memory (a.indices k) i := by
  have re:=h.data (2*i) (by omega)
  have im:=h.data (2*i+1) limit
  simp only [←Nat.add_assoc] at im
  simp only [NLAPolynomialDegree.readComplex,re,im]
theorem Transferred.matrix {a b k n m} (h : Transferred a b k (2*(n*m))) :
    rawMatrix b.memory (b.indices k) n m=rawMatrix a.memory (a.indices k) n m := by
  funext i j
  apply h.read
  have hi:=i.isLt
  have hj:=j.isLt
  have mult:=Nat.mul_le_mul_right m (show i.val+1≤n by omega)
  rw [Nat.add_mul,one_mul] at mult
  omega
theorem Transferred.vector {a b k n} (h : Transferred a b k (2*n)) :
    vectorWords n b.memory (b.indices k)=vectorWords n a.memory (a.indices k) := by
  funext i
  apply h.read
  have:=i.isLt;omega
end NLARootBatch.RankStorage
end
