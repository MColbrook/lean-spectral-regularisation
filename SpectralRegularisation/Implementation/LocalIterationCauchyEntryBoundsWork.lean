module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryProgramWork

@[expose] public section

/-! Attributed two-word memory-frame and shift arguments, and layout/log
bounds for the already kernel-checked scalar caller. No code is trusted
through native execution. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryBounds
open NLAPolynomialDegree NLALocalIterationScalarCauchyJetProgram

/-- Same two-word frame argument as NLAGraeffeProgramCaches.readComplex_frame. -/
theorem readComplex_frame (old new : ℕ → ℝ) (base out words i : ℕ)
    (hm : ∀ x,x<out ∨ out+words ≤ x → new x=old x)
    (hsep : base+2*i+2 ≤ out ∨ out+words ≤ base+2*i) :
    readComplex new base i=readComplex old base i := by
  apply Complex.ext
  · apply hm;omega
  · apply hm;omega

/-- Same coordinate translation as the checked ordinary rectangular transpose. -/
theorem readComplex_shift (memory : ℕ → ℝ) (base offset i : ℕ) :
    readComplex memory (base+2*offset) i=readComplex memory base (offset+i) := by
  apply Complex.ext <;> dsimp [readComplex]
  all_goals congr 1; ring

theorem scalar_layout (n m B : ℕ) :
    B ≤ NLALocalIterationScalarCauchyJetProgram.valueBase n m B ∧
    B ≤ NLALocalIterationScalarCauchyJetProgram.derivativeBase n m B ∧
    NLALocalIterationScalarCauchyJetProgram.valueBase n m B+2*m ≤
      NLALocalIterationScalarCauchyJetProgram.finalEnd n m B ∧
    NLALocalIterationScalarCauchyJetProgram.derivativeBase n m B+2*m ≤
      NLALocalIterationScalarCauchyJetProgram.finalEnd n m B := by
  have h0:=NLALocalIterationScalarCauchyJetLayout.numeratorEnd_ge n B
  have h1:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (numeratorEnd n B)
  have h2:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (firstJetEnd n m B)
  have h01 : numeratorEnd n B ≤ firstJetEnd n m B:=h1.1.trans h1.2.1
  have h12 : firstJetEnd n m B ≤ secondJetEnd n m B:=h2.1.trans h2.2.1
  have hB : B ≤ secondJetEnd n m B:=h0.trans (h01.trans h12)
  dsimp [valueBase,derivativeBase,finalEnd]
  omega

def rateConstant : ℕ := NLALocalIterationScalarCauchyJetLog.rateConstant+60

theorem clock_bound (n m : ℕ) :
    NLALocalIterationCauchyEntryProgram.clock n m ≤
      rateConstant*(n+m+4)*(NLAFFTClientScalarLogBounds.logSize (n+m+4))^5 := by
  have h:=NLALocalIterationScalarCauchyJetLog.clock_bound n m
  have hSize:=NLALocalIterationPolynomialJetLog.size_le_weight n m
  have hLinear : 24*m+60 ≤ 60*(n+m+4):=by omega
  unfold NLALocalIterationCauchyEntryProgram.clock rateConstant
  nlinarith only [h,hSize,hLinear]

end NLALocalIterationCauchyEntryBounds
end

