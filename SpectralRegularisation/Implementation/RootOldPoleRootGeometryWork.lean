module

public import SpectralRegularisation.Implementation.RootOldPolePhysicalSourceWork
public import SpectralRegularisation.Implementation.LocalIterationRootGeometryWork

@[expose] public section

/-! Current-word input to the actual charpoly/root program. All geometry
is derived from the actual radius/initializer and earlier seed facts.
The source data is constructed internally by runtime_source_data. The
ordinary stored flat row equals the conjugate row because its words are
real; no conjugation or stored-similarity premise is added to Main. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleRootGeometry
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAPolynomialDegree Matrix NLARootOldPoleOneColumn
  NLARootOldPoleSeedFacts NLALocalIterationStoredReference
  NLALocalIterationRootGeometry NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped Matrix.Norms.L2Operator

theorem represented_words (n : ℕ) (s : MachineState) (c : ℝ)
    (hFlat : ∀ i : Fin n,readComplex s.memory (s.indices 17) i.val=(1:ℂ)/(c:ℂ))
    (hLeft : s.indices 18=s.indices 17)
    (hCore : readComplex s.memory (s.indices 16) 0=(s.registers 106165:ℂ)) :
    representedMatrix n 1 (s.indices 15) (s.indices 16) (s.indices 17) (s.indices 18) s.memory=
      diagonal (NLAIndividualMatrixVector.readVector n s.memory (s.indices 15))+
      column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17))*
        core (s.registers 106165)*
        (column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)))ᴴ := by
  have hR : rightMatrix n 1 (s.indices 18) s.memory=
      column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)) := by
    ext i j
    have hj : j.val=0 := by omega
    change readComplex s.memory (s.indices 18) (i.val*1+j.val)=
      readComplex s.memory (s.indices 17) i.val
    rw [hLeft,hj,mul_one,add_zero]
  have hL : leftMatrix n 1 (s.indices 17) s.memory=
      (column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)))ᴴ := by
    ext i j
    have hi : i.val=0 := by omega
    change readComplex s.memory (s.indices 17) (i.val*n+j.val)=
      star (readComplex s.memory (s.indices 17) j.val)
    rw [hi,zero_mul,zero_add,hFlat j]
    simp
  have hK : smallMatrix 1 (s.indices 16) s.memory=core (s.registers 106165) := by
    ext i j
    have hi : i.val=0 := by omega
    have hj : j.val=0 := by omega
    change readComplex s.memory (s.indices 16) (i.val*1+j.val)=(s.registers 106165:ℂ)
    simpa only [hi,hj,zero_mul,zero_add] using hCore
  unfold representedMatrix NLAReferenceCauchyPencilCharpoly.updatedMatrix
  rw [hR,hL,hK,Matrix.mul_assoc]
  rfl

/-- Attributed row-major entry bridge; zero repeated proof credit. -/
theorem square_words (n base : ℕ) (memory : ℕ → ℝ) :
    squareWords n base memory=readMatrix memory base n := by
  ext i j
  exact (NLARootSeedDualRowsMeaning.readMatrix_entry n base memory i j).symm

theorem runtime_geometry {n q R : ℕ} {radiusInitial initial final : MachineState}
    (A Xold Yold : CMatrix n) (f : SeedFacts n initial A Xold Yold)
    (radius : NLARootPaperDyadicRadius.Result radiusInitial initial)
    (h : NLARootOldPoleInitialRuntime.Result q R initial final) : Geometry final := by
  have hDim : final.indices 0=n := h.dimension.trans f.dimension
  obtain ⟨D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hGammaR,hGammaL,hError,hDiscr⟩:=
    NLARootOldPolePhysicalSource.runtime_source_data A Xold Yold f radius h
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

end NLARootOldPoleRootGeometry
end
