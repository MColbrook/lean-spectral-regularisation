module

public import SpectralRegularisation.Implementation.RootBatchMomentPairFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def pairMomentSourceHeaders : List ℕ := [190483,190482,192404,190345,192407,190436,
  192408,192300,192406,192200,192400,192401,192405,192201,192402,192403]
def pairMomentReadSafe (a : MachineState) (x : ℕ) : Prop :=
  x<a.indices 192100 ∨ a.indices 192100+2*(a.indices 192101)^2≤x
structure PairMomentSourceSafe (a : MachineState) (n : ℕ) (labels positions : ℕ→ℕ) : Prop where
  label : ∀ i,i<n → pairMomentReadSafe a (a.indices 190482+i)
  inverse : ∀ i,i<n → pairMomentReadSafe a (a.indices 192404+labels i)
  feature : ∀ i,i<n → ∀ e,e<2 → pairMomentReadSafe a
    (fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406)+e)
  product : ∀ i,i<n → ∀ e,e<2 → pairMomentReadSafe a
    (coarseMomentProductBase a+2*positions i+e)
/-- Preserving source words outside the moment arena is sufficient; the
growing arena and already written moments may change between loop steps. -/
theorem PairMomentOperands.transport_readonly {a b : MachineState} {n : ℕ}
    {u v : ℕ→ℂ} {labels positions : ℕ→ℕ}
    (d : PairMomentOperands a n u v labels positions)
    (safe : PairMomentSourceSafe a n labels positions)
    (ip : ∀ k,k∈pairMomentSourceHeaders → b.indices k=a.indices k)
    (front : a.indices 31≤b.indices 31)
    (mem : ∀ x,x<a.indices 31 → pairMomentReadSafe a x → b.memory x=a.memory x) :
    PairMomentOperands b n u v labels positions := by
  have feature : fineMomentFeatureBase b=fineMomentFeatureBase a := by
    simp only [fineMomentFeatureBase,ip 192300 (by decide),ip 190345 (by decide),
      ip 192407 (by decide),ip 190436 (by decide),ip 192408 (by decide)]
  have product : coarseMomentProductBase b=coarseMomentProductBase a := by
    simp only [coarseMomentProductBase,coarseMomentFeatureId,ip 192200 (by decide),
      ip 192400 (by decide),ip 192407 (by decide),ip 192401 (by decide),
      ip 192408 (by decide),ip 192405 (by decide),ip 192201 (by decide),
      ip 192402 (by decide),ip 192403 (by decide)]
  have F (i : ℕ) : fineMomentFeatureBase b+2*(i*b.indices 192408+b.indices 192406)=
      fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406) := by
    rw [feature,ip 192408 (by decide),ip 192406 (by decide)]
  constructor
  · exact (ip _ (by decide)).trans d.count
  · intro i hi
    rw [ip 190482 (by decide)]
    exact lt_of_lt_of_le (d.labelSpan i hi) front
  · intro i hi
    rw [ip 192404 (by decide)]
    exact lt_of_lt_of_le (d.mapSpan i hi) front
  · intro i hi
    rw [F]
    exact (d.featureSpan i hi).trans front
  · intro i hi
    rw [product]
    exact (d.productSpan i hi).trans front
  · intro i hi
    rw [ip 190482 (by decide),mem _ (d.labelSpan i hi) (safe.label i hi)]
    exact d.labelWords i hi
  · intro i hi
    rw [ip 192404 (by decide),mem _ (d.mapSpan i hi) (safe.inverse i hi)]
    exact d.mapWords i hi
  · intro i hi
    rw [F]
    have span:=d.featureSpan i hi
    have e0:=safe.feature i hi 0 (by decide)
    have e1:=safe.feature i hi 1 (by decide)
    have r0:=mem (fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406)+0) (by omega) e0
    have r1:=mem (fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406)+1) (by omega) e1
    simp only [Nat.add_zero] at r0
    simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,
      r0,r1] using d.featureWords i hi
  · intro i hi
    rw [product]
    have span:=d.productSpan i hi
    have e0:=safe.product i hi 0 (by decide)
    have e1:=safe.product i hi 1 (by decide)
    have r0:=mem (coarseMomentProductBase a+2*positions i+0) (by omega) e0
    have r1:=mem (coarseMomentProductBase a+2*positions i+1) (by omega) e1
    simp only [Nat.add_zero] at r0
    simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,
      r0,r1] using d.productWords i hi
#print axioms PairMomentOperands.transport_readonly
end NLARootBatch.MomentConstruction
end
