module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductFramesWork; original source SHA256
f260476c04456fed2f703d29367b115ed55b724672237558e47cd8d7601527ff. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductDataWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryLayoutWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductFrames
open NLAFFTClientReferenceCauchyQueryLayout

def productEnd (n k B : ℕ) : ℕ := B+2*k*n

def tableEnd (radix n k count B : ℕ) : ℕ :=
  NLAFFTClientScalarCauchyQueryData.finalEnd radix n count
    (scratch n k count (productEnd n k B))

theorem productEnd_ge (n k B : ℕ) : B≤ productEnd n k B := by
  unfold productEnd
  omega

theorem scalar_finalEnd_ge (radix n count B : ℕ) :
    B≤ NLAFFTClientScalarCauchyQueryData.finalEnd radix n count B := by
  open NLAFFTClientScalarCauchyQueryData in
  have hA : B≤ firstArena radix n B := firstArena_ge radix n B
  have hE : firstArena radix n B≤ firstEnd radix n count B :=
    NLAFFTClientScalarCauchyEvaluationSecond.arenaEnd_ge radix (capacity n) count
      (firstArena radix n B)
  have hO : firstEnd radix n count B≤ outputBase radix n count B :=
    NLAFFTClientScalarCauchyEvaluationSecond.arenaEnd_ge radix (capacity n) count
      (firstEnd radix n count B)
  have hF : outputBase radix n count B≤ finalEnd radix n count B := by
    unfold finalEnd
    omega
  exact hA.trans (hE.trans (hO.trans hF))

theorem scratch_ge_base (n k count B : ℕ) : B≤ scratch n k count B := by
  unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd samples
  omega

theorem tableEnd_ge_productEnd (radix n k count B : ℕ) :
    productEnd n k B≤ tableEnd radix n k count B :=
  (scratch_ge_base n k count (productEnd n k B)).trans
    (scalar_finalEnd_ge radix n count (scratch n k count (productEnd n k B)))

theorem tableEnd_ge_base (radix n k count B : ℕ) : B≤ tableEnd radix n k count B :=
  (productEnd_ge n k B).trans (tableEnd_ge_productEnd radix n k count B)

theorem tableEnd_gap (radix n k count B : ℕ) :
    productEnd n k B+2*count*k*k≤ tableEnd radix n k count B := by
  have h : productEnd n k B+2*count*k*k≤
      scratch n k count (productEnd n k B) := by
    unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd samples
    nlinarith
  exact h.trans (scalar_finalEnd_ge radix n count _)

theorem p0End_before_tableEnd (radix n k count B : ℕ) :
    p0Base n k count (productEnd n k B)+2*count≤ tableEnd radix n k count B := by
  have h : p0Base n k count (productEnd n k B)+2*count≤
      scratch n k count (productEnd n k B) := by
    unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd samples
    omega
  exact h.trans (scalar_finalEnd_ge radix n count _)

theorem left_source_after_product (onLeft : Bool) (n k R B : ℕ)
    (hR : R+2*n*k≤ B) :
    (if onLeft then B else R)+2*k*n≤ productEnd n k B := by
  cases onLeft <;> simp only [Bool.false_eq_true,↓reduceIte,productEnd] <;> nlinarith

theorem right_source_after_product (onLeft : Bool) (n k R B : ℕ)
    (hR : R+2*n*k≤ B) :
    (if onLeft then R else B)+2*n*k≤ productEnd n k B := by
  cases onLeft <;> simp only [Bool.false_eq_true,↓reduceIte,productEnd] <;> nlinarith

end NLAFFTClientResolventQueryProductFrames
