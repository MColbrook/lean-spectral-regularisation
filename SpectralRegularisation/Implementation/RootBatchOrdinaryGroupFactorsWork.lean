module

public import SpectralRegularisation.Implementation.RootBatchConvertedGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- Fixed raw group preprocessing. It produces an ordinary row-major thin
basis for the packed quantizer, an ordinary padded H with the original rank
as its stride, and the original matrix pointer for the exceptional row. -/
theorem ordinary_group_factors (a : MachineState) (pc : a.pc=0)
    (span : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31) :
    ∃ t g q,execute prepareGroupFactor t a=some g ∧ Halted prepareGroupFactor g ∧
      t≤2200*(a.indices 0+1)*(a.indices 1+1)^2 ∧ q≤min (a.indices 0) (a.indices 1) ∧
      g.indices 132852=a.indices 0 ∧ g.indices 132853=q ∧ g.indices 143000=a.indices 1 ∧ g.indices 132754=a.indices 15 ∧
      g.indices 132854+2*(a.indices 0*q)≤g.indices 31 ∧ g.indices 132780+2*a.indices 1*a.indices 1≤g.indices 31 ∧
      (∀ i<a.indices 0,∀ j<a.indices 1,
        NLAPolynomialDegree.readComplex g.memory (g.indices 132754) (i*a.indices 1+j)=
        ∑ k∈Finset.range q,NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)*
          NLAPolynomialDegree.readComplex g.memory (g.indices 132780) (k*a.indices 1+j)) ∧
      (∀ i<a.indices 0,∀ k<q,‖NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)‖≤1) ∧
      (∀ x,x<a.indices 31 → g.memory x=a.memory x) ∧ a.indices 31≤g.indices 31 := by
  obtain ⟨t,f,q,ex,hh,cost,qle,fac,bound,old,h⟩:=construct_group_factors_with_output a pc span
  obtain ⟨u,g,go,hg,limit,rows,rank,width,src,front,us,hs,U,H,keep⟩:=convert_factor a f q h
  have savedMem (x : ℕ) (hx : x<a.indices 31) : g.memory x=a.memory x:=(keep x hx).trans (old x hx)
  have sh:=qle.trans (min_le_right ..)
  have time : t+1+u≤2200*(a.indices 0+1)*(a.indices 1+1)^2:=by
    unfold NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound at limit
    have qr:=Nat.mul_le_mul_left (a.indices 0) sh
    ring_nf at cost limit ⊢
    omega
  refine ⟨_,_,q,execute_sequence _ _ _ _ _ _ _ ex hh go,halted_sequence _ _ _ hg,time,qle,rows,rank,width,src,us,hs,?_,?_,savedMem,by change a.indices 31≤g.indices 31;omega⟩
  · intro i hi j hj
    change NLAPolynomialDegree.readComplex g.memory (g.indices 132754) _=_;rw [src]
    have endrow : i*a.indices 1+a.indices 1≤a.indices 0*a.indices 1:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
    rw [NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ savedMem (by omega),fac i hi j hj]
    apply Finset.sum_congr rfl;intro k kh
    change generatedBasis a f i k*generatedThin a f k j=NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)*NLAPolynomialDegree.readComplex g.memory (g.indices 132780) (k*a.indices 1+j)
    rw [U i hi k (Finset.mem_range.mp kh),H k (Finset.mem_range.mp kh) j hj]
  · intro i hi k hk;change ‖NLAPolynomialDegree.readComplex g.memory (g.indices 132854) _‖≤_;rw [U i hi k hk];exact bound i hi k hk
end NLARootBatch.Packed
end
