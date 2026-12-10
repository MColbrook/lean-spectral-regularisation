module

public import SpectralRegularisation.Implementation.FastL1SweepSourceModelWork
public import SpectralRegularisation.Implementation.FastL1SourceSetMathWork
public import SpectralRegularisation.Implementation.FastL1SweepOutputMathWork
public import SpectralRegularisation.Implementation.FastL1DefinitionsWork

@[expose] public section

/-! The actual queried candidate set is exactly the original-label
quadrant. The output invariant then records attained original l1
distances and all required quadrant upper bounds. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepCandidates
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1RecordGenerateMath NLAFastL1GeneratedPointMath
  NLAFastL1SweepSourceModel NLAFastL1SourceSetMath NLAFastL1TreePrefixMetadata
  NLAFastL1SweepPrefixMath NLAFastL1ReflectionMath NLAFastL1Geometry NLAPolynomialDegree
  NLAFastL1SweepOutputMath

def candidates (n source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ) (q : ℕ) : Finset ℕ:=
  (Finset.range n).filter (fun j=>j≠q ∧
    sx*original (source+2*q) ≤ sx*original (source+2*j) ∧
    sy*original (source+2*q+1) ≤ sy*original (source+2*j+1))

theorem query_set (n source D i : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ)
    (h : Model n source original sx sy xs ys xLabels yLabels) (hi : i<xs.length)
    (hSize : ys.length ≤ 2^D) :
    activePrefix ys 0 D yLabels (keyPrefix xs xLabels (key (xs.getD i defaultRecord)))
      (xLabels i) (-payload (xs.getD i defaultRecord))=
        candidates n source original sx sy (xLabels i) := by
  rw [(h.x_rank i hi).2,x_ykey]
  exact queried_set_original n source D (xLabels i) original sx sy xs ys xLabels yLabels hSize
    h.x_rank h.x_original h.y_rank h.y_original

theorem candidates_reflection (n source q : ℕ) (original : ℕ → ℝ) (a b : Bool) :
    candidates n source original (reflectionSign a) (reflectionSign b) q=
      quadrant n (fun j=>readComplex original source j) q a b := by
  cases a <;> cases b <;> ext j <;> simp [candidates,quadrant,reflectionSign,reflect,readComplex]

theorem candidate_distance (n source q j : ℕ) (original : ℕ → ℝ) (a b : Bool)
    (hj : j∈candidates n source original (reflectionSign a) (reflectionSign b) q) :
    j<n ∧ j≠q ∧ score original source (reflectionSign a) (reflectionSign b) j-
      score original source (reflectionSign a) (reflectionSign b) q=NLAFastL1Nearest.distance original source q j := by
  rw [candidates_reflection] at hj
  obtain ⟨hBound,hNe,hRe,hIm⟩:=(mem_quadrant n (fun j=>readComplex original source j) q j a b).mp hj
  have hScore:=reflected_difference_distance a b original source q j hRe hIm
  have hDistance : NLAFastL1Nearest.distance original source q j=
      l1 (readComplex original source j-readComplex original source q):=by
    simp only [NLAFastL1Nearest.distance,l1,Complex.sub_re,Complex.sub_im,abs_sub_comm]
  exact ⟨hBound,hNe,hScore.symm.trans hDistance.symm⟩

theorem result_reflected (n source q : ℕ) (original : ℕ → ℝ) (a b : Bool) (baseline : ℕ → ℝ) (value : ℝ)
    (hBaseline : ∃ j,j<n ∧ j≠q ∧ baseline q=NLAFastL1Nearest.distance original source q j)
    (hResult : Result (score original source (reflectionSign a) (reflectionSign b)) baseline
      (candidates n source original (reflectionSign a) (reflectionSign b)) q value) :
    (∃ j,j<n ∧ j≠q ∧ value=NLAFastL1Nearest.distance original source q j) ∧ value ≤ baseline q ∧
      ∀ j,j∈quadrant n (fun k=>readComplex original source k) q a b →
        value ≤ NLAFastL1Nearest.distance original source q j := by
  refine ⟨?_,hResult.2.1,?_⟩
  · rcases hResult.1 with hOld|⟨j,hj,hValue⟩
    · obtain ⟨j,hj,hNe,hDistance⟩:=hBaseline
      exact ⟨j,hj,hNe,hOld.trans hDistance⟩
    · obtain ⟨hBound,hNe,hDistance⟩:=candidate_distance n source q j original a b hj
      exact ⟨j,hBound,hNe,hValue.trans hDistance⟩
  · intro j hj
    have hMember : j∈candidates n source original (reflectionSign a) (reflectionSign b) q:=by
      rw [candidates_reflection]
      exact hj
    have hDistance:=(candidate_distance n source q j original a b hMember).2.2
    rw [←hDistance]
    exact hResult.2.2 j hMember

end NLAFastL1SweepCandidates
end
