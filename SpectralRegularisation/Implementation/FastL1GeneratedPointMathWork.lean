module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateMathWork
public import SpectralRegularisation.Implementation.FastL1ReflectionMathWork

@[expose] public section

/-! Generated-record values agree exactly with the original paired
coordinates and four reflected dominance scores. Existing checked
four-quadrant geometry is reused without changing its constants. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1GeneratedPointMath
open NLAFastL1Record NLAFastL1RecordGenerateMath NLAFastL1ReflectionMath
  NLAFastL1Geometry NLAPolynomialDegree

def reflectionSign (negate : Bool) : ℝ:=if negate then -1 else 1

def score (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) : ℝ:=
  sx*memory (source+2*j)+sy*memory (source+2*j+1)

theorem x_score (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) :
    payload (makeRecord true memory source sx sy j)-key (makeRecord true memory source sx sy j)=
      score memory source sx sy j := by
  simp only [makeRecord,recordFor,ite_true,payload_mk,key_mk,score]
  ring

theorem x_ykey (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) :
    -payload (makeRecord true memory source sx sy j)=key (makeRecord false memory source sx sy j) := rfl

theorem x_key (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) :
    key (makeRecord true memory source sx sy j)=-(sx*memory (source+2*j)) := rfl

theorem y_key (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) :
    key (makeRecord false memory source sx sy j)=-(sy*memory (source+2*j+1)) := rfl

theorem reflected_score (a b : Bool) (memory : ℕ → ℝ) (source j : ℕ) :
    score memory source (reflectionSign a) (reflectionSign b) j=
      (reflect a b (readComplex memory source j)).re+(reflect a b (readComplex memory source j)).im := by
  cases a <;> cases b <;> simp [score,reflectionSign,reflect,readComplex]

theorem reflected_difference_distance (a b : Bool) (memory : ℕ → ℝ) (source i j : ℕ)
    (hRe : (reflect a b (readComplex memory source i)).re ≤ (reflect a b (readComplex memory source j)).re)
    (hIm : (reflect a b (readComplex memory source i)).im ≤ (reflect a b (readComplex memory source j)).im) :
    l1 (readComplex memory source j-readComplex memory source i)=
      score memory source (reflectionSign a) (reflectionSign b) j-
      score memory source (reflectionSign a) (reflectionSign b) i := by
  rw [reflected_score,reflected_score]
  exact dominance_distance a b _ _ hRe hIm

end NLAFastL1GeneratedPointMath
end
