module

public import SpectralRegularisation.Implementation.RootAdoptionGeometryBridgeWork
public import SpectralRegularisation.Implementation.RootInitialMatchedRootsWork

@[expose] public section

/-! Actual stronger-precision root execution aligned with the physical
initial SourceData. Reuse the already checked root-family relabelling;
all stored matrices, original H and Gram data are retained. The eta
margin is converted to the existing transfer guards as a conclusion. -/
noncomputable section
set_option autoImplicit false
namespace NLARootAdoptionMatchedSource
open DeterministicSpectralRegularisation Polynomial NLARootLocalStagePotential
  NLAResolventTrueVectors NLARootInitialReferenceController
  NLARootAdoptionGeometryBridge
open scoped BigOperators

theorem matched_roots {n : ℕ} (s : MachineState) (hDimension : s.indices 0=n)
    (D : SourceData n 1 1) (hWords : SourceWords n s D)
    (hGeometry : NLALocalIterationRootGeometry.Geometry s)
    (p : Parameters) (hn : p.n=n) (hL : s.indices 91010=p.L) (hOriginalH : D.H=H p) :
    ∃ (ticks : ℕ) (out : MachineState) (D' : SourceData n 1 1),
      execute NLARootAdoptionRoot.rootProgram ticks {s with pc:=0}=some out ∧
      Halted NLARootAdoptionRoot.rootProgram out ∧ out.pc=NLARootAdoptionRoot.size ∧
      NLALocalIterationImplicitReference.Result
        (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out ∧
      out.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
      (ticks:ℝ) ≤ NLARootAdoptionRoot.timeBudget {s with pc:=0} ∧
      SourceWords n s D' ∧ D'.B=D.B ∧ D'.H=D.H ∧ D'.γR=D.γR ∧ D'.γL=D.γL ∧
      (∀ i : Fin n,‖D'.μ i‖ ≤ 2) ∧
      (∀ i : Fin n,‖NLAPolynomialDegree.readComplex out.memory (out.indices 96081) i.val-D'.μ i‖ ≤
        eta p*(D'.H⁻¹)^(100*n)) ∧
      (∀ i : Fin n,‖NLAPolynomialDegree.readComplex out.memory (out.indices 96081) i.val-D'.μ i‖ ≤
        (D'.H⁻¹)^(60*n)) ∧
      Function.Injective (fun i : Fin n=>NLAPolynomialDegree.readComplex out.memory (out.indices 96081) i.val) ∧
      (∀ i j : Fin n,NLAPolynomialDegree.readComplex out.memory (out.indices 96081) i.val≠D'.eigenvals j) := by
  subst n
  rcases hWords with ⟨hB,hX,hW,hNodes,hQ,hS,hF0,hF,hH,hRefGap⟩
  have hPhysical : D.B=NLALocalIterationStoredReference.currentMatrix s :=
    hB.trans (NLARootOldPoleRootGeometry.square_words (s.indices 0) (s.indices 21) s.memory).symm
  have hLogical : D.B=NLALocalIterationImplicitReference.currentMatrix {s with pc:=0} :=
    hPhysical.trans (implicit_current_eq_dense hGeometry).symm
  have hGeometry0 : NLALocalIterationRootGeometry.Geometry {s with pc:=0} := {hGeometry with}
  obtain ⟨ticks,out,he,hh,hpc,hResult,hBits,hClock,values,hFactor,hNorm,hNear⟩:=
    NLARootAdoptionRoot.rootProgram_matched_for_paper_adoption {s with pc:=0} rfl
      (implicit_geometry hGeometry0) p hn.symm hL
  have hFactorD : D.B.charpoly=∏ i,(X-C (values i)) := by
    rw [hLogical]
    exact hFactor
  obtain ⟨D',hMu,hDB,hDX,hDW,hDNodes,hDQ,hDF,hDS,hDH,hGammaR,hGammaL⟩:=
    NLARootOldPoleMatchedSource.exists_aligned_source D values hFactorD
  have hWords' : SourceWords (s.indices 0) s D' := by
    unfold SourceWords
    rw [hDB,hDX,hDW,hDNodes,hDQ,hDF,hDS,hDH]
    exact ⟨hB,hX,hW,hNodes,hQ,hS,hF0,hF,hH,hRefGap⟩
  let z : Fin (s.indices 0)→ℂ := fun i=>
    NLAPolynomialDegree.readComplex out.memory (out.indices 96081) i.val
  have hStrong (i : Fin (s.indices 0)) : ‖z i-D'.μ i‖ ≤ eta p*(D'.H⁻¹)^(100*s.indices 0) := by
    dsimp only [z]
    rw [hMu,hDH,hOriginalH]
    simpa only [hn] using hNear i
  have hTransfer (i : Fin (s.indices 0)) : ‖z i-D'.μ i‖ ≤ (D'.H⁻¹)^(60*s.indices 0) :=
    (hStrong i).trans (adoption_radius_le_transfer p D')
  have hNorm' (i : Fin (s.indices 0)) : ‖D'.μ i‖ ≤ 2 := by
    rw [hMu]
    exact hNorm i
  exact ⟨ticks,out,D',he,hh,hpc,hResult,hBits,hClock,hWords',hDB,hDH,hGammaR,hGammaL,
    hNorm',hStrong,hTransfer,NLASourceDiagonalisationAccuracy.source_queries_injective D' z hTransfer,
    NLARootOldPoleMatchedSource.matched_queries_away D' z hTransfer⟩

end NLARootAdoptionMatchedSource
end
