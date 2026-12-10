module

public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

/-- Persistent numerical inputs precede the in-place accumulator. The
frontier also covers the accumulator itself. -/
structure GroupReadBounds (G : SelectedGroup) (a : MachineState) (left : Bool) (B : ℕ) : Prop where
  uCols : ∀ p,a.indices (columnPort p)+G.rank≤B
  uBias : ∀ p,a.indices (biasPort p)+G.size≤B
  rCols : ∀ p,a.indices (nextColumn p)+G.size≤B
  rBias : ∀ p,a.indices (nextBias p)+G.height≤B
  target : a.indices 132750+2≤B
  poles : ∀ j<G.size,a.indices 132751+2*j+2≤B
  raw : ∀ i<G.size,∀ j<a.indices 143000,a.indices 132754+2*i*a.indices 143000+2*j+2≤B
  thin : a.indices 132780+2*a.indices 143000*a.indices 143000≤B
  cofactor : compactRowBase a left+2*a.indices 143000≤B

structure GroupWordFrame (a f : MachineState) (B : ℕ) : Prop where
  words : ∀ x,x<B → f.memory x=a.memory x
  front : f.indices 31=a.indices 31
  directory : ∀ x∈groupNaturalFields,f.indices x.2=a.indices x.2
  reals : ∀ x∈groupRealFields,f.registers x.2=a.registers x.2
  width : f.indices 143000=a.indices 143000
  compact : ∀ side,compactRowBase f side=compactRowBase a side
  target : f.indices 132750=a.indices 132750
  sum : f.indices 132797=a.indices 132797

theorem GroupWordFrame.node {a f : MachineState} {B : ℕ} (h : GroupWordFrame a f B) (pos : ℕ) (span : pos+2≤B) :
    complexWord f.memory pos=complexWord a.memory pos :=by
  apply Complex.ext <;> apply h.words <;> omega

theorem GroupWordFrame.original {a f : MachineState} {G : SelectedGroup} {B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (i : ℕ) (hi : i<G.size) :
    originalTerm f left i=originalTerm a left i :=by
  have source:=h.directory (8,132754) (by decide +kernel)
  unfold originalTerm;rw [h.width];apply Finset.sum_congr rfl;intro j hj
  have low:=Finset.mem_range.mp hj
  have same : NLAPolynomialDegree.readComplex f.memory (a.indices 132754+2*i*a.indices 143000) j=
      NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*i*a.indices 143000) j:=
    NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.words (cap.raw i hi j low)
  have vec : compactValue f left j=compactValue a left j:=by
    unfold compactValue;rw [h.compact];apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.words
    have sp:=cap.cofactor;omega
  change f.indices 132754=a.indices 132754 at source
  simp only [source,h.width,same,vec]

theorem GroupWordFrame.factor {a f : MachineState} {G : SelectedGroup} {B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (k j : ℕ)
    (hk : k<a.indices 143000) (hj : j<a.indices 143000) : thinFactorWord f k j=thinFactorWord a k j :=by
  have src : f.indices 132780=a.indices 132780:=h.directory (9,132780) (by decide +kernel)
  unfold thinFactorWord;rw [src,h.width]
  apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.words
  have hi : k*a.indices 143000+a.indices 143000≤a.indices 143000*a.indices 143000:=by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hk
  have s:=cap.thin;rw [Nat.mul_assoc] at s;omega

theorem GroupWordFrame.transform {a f : MachineState} {G : SelectedGroup} {B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (k : ℕ) (hk : k<a.indices 143000) :
    transformedCoeff f left k=transformedCoeff a left k :=by
  unfold transformedCoeff;rw [h.width];apply Finset.sum_congr rfl;intro j hj
  have jlt:=Finset.mem_range.mp hj
  have fx:=h.factor cap k j hk jlt
  unfold thinFactorWord at fx;rw [h.width] at fx
  have vr : NLAPolynomialDegree.readComplex f.memory (compactRowBase f left) j=NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j:=by
    rw [h.compact];apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.words
    have sp:=cap.cofactor;omega
  rw [fx,vr]
end NLARootBatch.Packed
end
