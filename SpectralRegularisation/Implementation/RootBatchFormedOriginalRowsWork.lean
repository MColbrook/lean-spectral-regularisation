module

public import SpectralRegularisation.Implementation.RootBatchOriginalThinNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- The cofactor vector read by the exceptional row and the original numerator
matrix both predate the thin-factor multiply. Its physical output is exactly
the vector consumed by the packed rows; the equality holds for every row. -/
theorem formed_original_rows (left : Bool) (a : MachineState) (pc : a.pc=0) (rows w : ℕ)
    (mat : Bool→ℕ→ℕ→ℝ) (small : w≤a.indices 143000)
    (hSpan : a.indices 132780+2*a.indices 143000*a.indices 143000≤a.indices 31)
    (vSpan : compactRowBase a left+2*a.indices 143000≤a.indices 31)
    (aSpan : ∀ i<rows,∀ j<a.indices 143000,a.indices 132754+2*i*a.indices 143000+2*j+2≤a.indices 31)
    (factor : ∀ i<rows,∀ j<a.indices 143000,
      NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*i*a.indices 143000) j=
      ∑ k∈Finset.range w,(⟨mat false i k,mat true i k⟩:ℂ)*thinFactorWord a k j) :
    ∃ t f,execute (groupTransform left) t a=some f ∧ Halted (groupTransform left) f ∧
      t≤18*a.indices 143000^2+32*a.indices 143000+39 ∧
      f.indices 31=a.indices 31+2*a.indices 143000 ∧
      f.indices 132711=a.indices 31 ∧ f.indices 132712=a.indices 31+1 ∧ f.indices 132704=2 ∧
      (∀ i<rows,nearRowSum (rowSnapshot f i)=trueComplexProduct f w mat i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,f,ex,done,cost,realp,imagp,step,raw,stride,width,top,formed,saved⟩:=
    form_thin_coordinates left a pc hSpan vSpan
  have matrixBase : f.indices 132754=a.indices 132754:=by
    apply execute_keeps_index _ _ _ _ _ _ ex
    cases left <;> unfold programKeepsIndex <;> decide +kernel
  have vx (j : ℕ) (hj : j<a.indices 143000) :
      NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=compactValue a left j := by
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ saved;omega
  refine ⟨t,f,ex,done,cost,top,realp,imagp,step,?_,saved⟩;intro i hi
  apply original_and_thin_numerators left i w width stride raw (by omega) step vx _ (fun k hk=>formed k (hk.trans_le small))
  intro j hj
  have addr : exactRowAddr (rowSnapshot f i)=a.indices 132754+2*i*a.indices 143000:=by
    simp [exactRowAddr,rowSnapshot,matrixBase,width]
  rw [addr,NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ saved (aSpan i hi j hj)]
  exact factor i hi j hj
end NLARootBatch.Packed
end
