module

public import SpectralRegularisation.Implementation.RootOldPoleRuntimeMeaningWork
public import SpectralRegularisation.Implementation.RootOldPoleSeedFactsWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusExecutionWork

@[expose] public section

/-! Initial SourceData describes the actual returned machine words.
SeedFacts is constructed from StrongNormalized; radius/runtime Results
are constructed by the executed stages in the later whole caller.
No SourceData, root list, distance bound, norm bound or trace is supplied
as an independent Main premise. All original-H bounds are derived. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPolePhysicalSource
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAPolynomialDegree Matrix
  NLARootOldPoleSeedFacts NLARootOldPoleInitialRuntime NLARootOldPoleInitialSource
  NLARootOldPoleRuntimeMeaning NLARootOldPoleOneColumn NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator

theorem runtime_source_data {n q R : ℕ} {radiusInitial initial final : MachineState}
    (A Xold Yold : CMatrix n) (f : SeedFacts n initial A Xold Yold)
    (radius : NLARootPaperDyadicRadius.Result radiusInitial initial)
    (h : NLARootOldPoleInitialRuntime.Result q R initial final) :
    ∃ D : SourceData n 1 1,
      D.B=readMatrix final.memory (final.indices 21) n ∧
      D.X₀=readMatrix final.memory (final.indices 19) n ∧
      D.W₀=readMatrix final.memory (final.indices 20) n ∧
      D.eigenvals=NLAIndividualMatrixVector.readVector n final.memory (final.indices 15) ∧
      D.Q=column (NLAIndividualMatrixVector.readVector n final.memory (final.indices 17)) ∧
      D.S=column (NLAIndividualMatrixVector.readVector n final.memory (final.indices 17)) ∧
      D.F=core (final.registers 106165) ∧ D.H=paperH n initial ∧
      D.γR=(fun _=>gram initial final) ∧ D.γL=(fun _=>gram initial final) ∧
      ‖D.B-A‖ < initial.registers 90000/3 ∧
      8*NLARootOldPoleReferenceDistance.paperG0 n (initial.registers 90000) ≤ ‖D.B.charpoly.discr‖ := by
  have hDimension:=f.dimension
  subst n
  have h0 : radiusInitial.indices 0=initial.indices 0 :=
    (radius.indices 0 (by decide) (by decide)).symm
  have hL : radiusInitial.indices 91010=initial.indices 91010 :=
    (radius.indices 91010 (by decide) (by decide)).symm
  have hm : radiusInitial.indices 107700=initial.indices 107700 :=
    (radius.indices 107700 (by decide) (by decide)).symm
  have hd : radiusInitial.registers 90000=initial.registers 90000 :=
    (radius.reals 90000 (by decide)).symm
  have hNext:=radius.next_failure
  unfold NLARootPaperDyadicRadius.threshold at hNext
  rw [h0,hL,hm,hd] at hNext
  have hM : 1 ≤ initial.indices 107700 := by
    by_contra hNot
    have hZero : initial.indices 107700=0 := by omega
    have hThresholdZero : NLARootPaperDyadicRadius.threshold radiusInitial=0 := by
      unfold NLARootPaperDyadicRadius.threshold
      rw [hm,hZero]
      norm_num
    have hPositive : 0 < NLARootPaperDyadicRadius.threshold radiusInitial :=
      (sq_pos_of_pos radius.positive).trans_le radius.feasible
    rw [hThresholdZero] at hPositive
    linarith only [hPositive]
  let v:=NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17)
  have hv (i : Fin (initial.indices 0)) : v i=(1:ℂ)/(final.registers 106150:ℂ) := h.flat_words i
  obtain ⟨D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hGammaR,hGammaL,hError,hDiscr⟩:=
    NLARootOldPoleInitialSource.exists_initial_source_data (initial.registers 90000) (initial.registers 106180)
      f.order f.level_positive hM f.delta_positive f.delta_half f.cover radius.positive radius.lt_one.le hNext
      A (mat (initial.indices 0) initial 91086) Xold Yold
      (mat (initial.indices 0) initial 91088) (mat (initial.indices 0) initial 91089)
      (nodes (initial.indices 0) initial) v (final.registers 106150) (gram initial final)
      f.input_norm f.error f.raw_condition f.right_bound f.dual_bound f.individual.1 f.individual.2
      f.inverse.1 f.inverse.2 f.diagonalization f.node_gap f.node_norm h.scale_positive hv
      (by rw [←flat_vector_eq initial final];exact h.norm_window.2)
      h.gram_formula h.gram_window.1 (column_Gram h)
  have hBPhysical : D.B=readMatrix final.memory (final.indices 21) (initial.indices 0) :=
    hB.trans (matrix_value h).symm
  have hBasis:=NLARootOldPoleInitialRuntimeOutputViews.basis_words h f.x_span f.y_span
  have hNodesPhysical : D.eigenvals=NLAIndividualMatrixVector.readVector
      (initial.indices 0) final.memory (final.indices 15) := by
    rw [hNodes]
    funext i
    exact (NLARootOldPoleInitialRuntimeOutputViews.node_words h f.nodes_span i).symm
  have hFPhysical : D.F=core (final.registers 106165) := by
    rw [hF,core_value h]
    rfl
  exact ⟨D,hBPhysical,hX.trans hBasis.1.symm,hY.trans hBasis.2.symm,hNodesPhysical,
    hQ,hS,hFPhysical,hH,hGammaR,hGammaL,hError,hDiscr⟩

end NLARootOldPolePhysicalSource
end
