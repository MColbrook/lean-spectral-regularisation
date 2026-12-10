module

public import SpectralRegularisation.Implementation.RootOldPoleRootGeometryWork
public import SpectralRegularisation.Implementation.RootBatchStarterSourceWork

@[expose] public section

/-! Transport of the existing old-pole memory geometry at a prevalidated
incoming radius. This provides the actual input to the implicit root code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAPolynomialDegree Matrix NLARootOldPoleOneColumn NLARootOldPoleRootGeometry
  NLARootOldPoleSeedFacts NLALocalIterationStoredReference
  NLALocalIterationRootGeometry NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped Matrix.Norms.L2Operator

theorem starter_geometry {n q R : ℕ} {initial final : MachineState}
    (A Xold Yold : CMatrix n) (f : SeedFacts n initial A Xold Yold)
    (hM : 1 ≤ initial.indices 107700) (hr : 0 < initial.registers 106180) (hrOne : initial.registers 106180≤1)
    (hNext : initial.registers 90000^2*(initial.indices 107700:ℝ)/
      ((2:ℝ)^40*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ)) < (2*initial.registers 106180)^2)
    (h : NLARootOldPoleInitialRuntime.Result q R initial final) : Geometry final := by
  have hDim : final.indices 0=n := h.dimension.trans f.dimension
  obtain ⟨D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hGammaR,hGammaL,hError,hDiscr⟩:=
    starter_source_data A Xold Yold f hM hr hrOne hNext h
  have hFlat (i : Fin n) :
      readComplex final.memory (final.indices 17) i.val=(1:ℂ)/(final.registers 106150:ℂ) := by
    have hi : i.val < initial.indices 0 := by rw [f.dimension];exact i.isLt
    exact h.flat_words ⟨i.val,hi⟩
  have hC : representedMatrix n 1 (final.indices 15) (final.indices 16)
      (final.indices 17) (final.indices 18) final.memory=
      diagonal D.eigenvals+D.Q*D.F*D.Sᴴ := by
    rw [hNodes,hQ,hF,hS]
    exact represented_words n final (final.registers 106150) hFlat h.left_flat_pointer h.core_words
  have hFront : initial.indices 31 ≤ final.indices 31 := by
    rw [h.frontier]
    unfold NLARootOldPoleInitialRuntime.arenaEnd
    omega
  have hSpans:=NLARootOldPoleInitialRuntimeOutputViews.output_spans h
  rw [f.dimension] at hSpans
  refine {
    dimension:=?_
    nodes_before:=?_
    core_before:=?_
    left_before:=?_
    right_before:=?_
    x_before:=?_
    w_before:=?_
    b_before:=?_
    inverse:=?_
    represented:=?_
    current_norm:=?_
    reference_norm:=?_ }
  · change 2 ≤ final.indices 0
    rw [hDim];exact f.order
  · change final.indices 15+2*final.indices 0 ≤ final.indices 31
    rw [hDim,h.nodes_pointer]
    exact f.nodes_span.trans hFront
  · change final.indices 16+2*final.indices 1*final.indices 1 ≤ final.indices 31
    simpa only [h.width,mul_one] using hSpans.1
  · change final.indices 17+2*final.indices 1*final.indices 0 ≤ final.indices 31
    simpa only [h.width,hDim,mul_one] using hSpans.2.1
  · change final.indices 18+2*final.indices 0*final.indices 1 ≤ final.indices 31
    simpa only [h.left_flat_pointer,h.width,hDim,mul_one] using hSpans.2.1
  · change final.indices 19+2*final.indices 0*final.indices 0 ≤ final.indices 31
    rw [hDim,h.right_basis_pointer]
    exact le_trans (by simpa only [Nat.mul_assoc] using f.x_span) hFront
  · change final.indices 20+2*final.indices 0*final.indices 0 ≤ final.indices 31
    rw [hDim,h.left_basis_pointer]
    exact le_trans (by simpa only [Nat.mul_assoc] using f.y_span) hFront
  · change final.indices 21+2*final.indices 0*final.indices 0 ≤ final.indices 31
    simpa only [hDim,Nat.mul_assoc] using hSpans.2.2.le
  · unfold leftBasis rightBasis order
    rw [hDim]
    simp only [square_words]
    rw [←hY,←hX]
    exact D.inverse
  · unfold currentMatrix rightBasis leftBasis coordinateMatrix order width
    rw [hDim,h.width]
    simp only [square_words]
    rw [hC,←hB,←hX,←hY]
    exact D.matrix
  · unfold currentMatrix order
    rw [hDim]
    rw [square_words]
    rw [←hB];exact D.matrixNorm
  · unfold order
    rw [hDim]
    intro i
    change ‖NLAIndividualMatrixVector.readVector n final.memory (final.indices 15) i‖ ≤ 2
    rw [←hNodes];exact D.referenceNorm i

end NLARootBatch
end
