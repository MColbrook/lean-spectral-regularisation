module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorBlockLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision

def sourcePole {n r l : ℕ} (left : Bool) (D : SourceData n r l) (i : Fin n) : ℂ :=
  if left then star (D.eigenvals i) else D.eigenvals i

/-- Memory certificate for the rows already written. The matrix and pole
array are contiguous in their own intervals and share the sorted position. -/
structure NumeratorRows {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (start upto matrix poles : ℕ) (mem : ℕ→ℝ) : Prop where
  words : ∀ u, u<upto → ∀ i : Fin n, i.val=start+u → ∀ j, j<numeratorWidth left r l →
    NLAPolynomialDegree.readComplex mem matrix (u*numeratorWidth left r l+j)=
      scaledNumeratorEntry left D (sortedPermutation levels i) j
  nodes : ∀ u, u<upto → ∀ i : Fin n, i.val=start+u →
    NLAPolynomialDegree.readComplex mem poles u=sourcePole left D (sortedPermutation levels i)

theorem pair_preserved (m v : ℕ→ℝ) (a j : ℕ)
    (re : m (a+2*j)=v (a+2*j)) (im : m (a+2*j+1)=v (a+2*j+1)) :
    NLAPolynomialDegree.readComplex m a j=NLAPolynomialDegree.readComplex v a j := by
  unfold NLAPolynomialDegree.readComplex
  rw [re,im]

theorem append_numerator_rows {n r l : ℕ} {left : Bool} {D : SourceData n r l} {levels : Fin n→ℕ}
    {start u count matrix poles : ℕ} {a b f : ℕ→ℝ}
    (prior : NumeratorRows left D levels start u matrix poles a)
    (i : Fin n) (current : i.val=start+u) (inside : u<count)
    (separate : matrix+2*(count*numeratorWidth left r l)≤poles)
    (value : ∀ j, j<numeratorWidth left r l →
      NLAPolynomialDegree.readComplex b (matrix+2*(u*numeratorWidth left r l)) j=
        scaledNumeratorEntry left D (sortedPermutation levels i) j)
    (rowFrame : ∀ x, x<matrix+2*(u*numeratorWidth left r l) ∨
      matrix+2*(u*numeratorWidth left r l)+2*numeratorWidth left r l≤x → b x=a x)
    (node : NLAPolynomialDegree.readComplex f (poles+2*u) 0=sourcePole left D (sortedPermutation levels i))
    (poleFrame : ∀ x, x<poles+2*u ∨ poles+2*u+2≤x → f x=b x) :
    NumeratorRows left D levels start (u+1) matrix poles f := by
  let width:=numeratorWidth left r l
  have room : matrix+2*(u*width)+2*width≤poles := by
    have next : (u+1)*width≤count*width:=Nat.mul_le_mul_right width inside
    rw [Nat.add_mul,one_mul] at next
    change matrix+2*(count*width)≤poles at separate
    omega
  constructor
  · intro v bound h hv j hj
    change j<width at hj
    change NLAPolynomialDegree.readComplex f matrix (v*width+j)=_
    have vb : v≤u:=by omega
    have order := Nat.mul_le_mul_right width vb
    have before : NLAPolynomialDegree.readComplex f matrix (v*width+j)=NLAPolynomialDegree.readComplex b matrix (v*width+j) :=
      pair_preserved _ _ _ _ (poleFrame _ (Or.inl (by omega))) (poleFrame _ (Or.inl (by omega)))
    rw [before]
    rcases Nat.lt_or_eq_of_le vb with priorRow|equal
    · have limit : (v+1)*width≤u*width:=Nat.mul_le_mul_right width priorRow
      rw [Nat.add_mul,one_mul] at limit
      have old := pair_preserved b a matrix (v*width+j)
        (rowFrame _ (Or.inl (by change _ < matrix+2*(u*width);omega))) (rowFrame _ (Or.inl (by change _ < matrix+2*(u*width);omega)))
      exact old.trans (prior.words v priorRow h hv j hj)
    · subst v
      have same : h=i:=Fin.ext (hv.trans current.symm)
      subst h
      rw [←complex_row_address]
      exact value j hj
  · intro v bound h hv
    rcases Nat.lt_or_eq_of_le (show v≤u by omega) with priorRow|equal
    · have atPole:=pair_preserved f b poles v (poleFrame _ (Or.inl (by omega))) (poleFrame _ (Or.inl (by omega)))
      have old:=pair_preserved b a poles v (rowFrame _ (Or.inr (by change matrix+2*(u*width)+2*width≤_;omega)))
        (rowFrame _ (Or.inr (by change matrix+2*(u*width)+2*width≤_;omega)))
      exact atPole.trans (old.trans (prior.nodes v priorRow h hv))
    · subst v
      have same : h=i:=Fin.ext (hv.trans current.symm)
      subst h
      simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero] using node
end NLARootBatch.ReferenceTransport
end
