module

public import SpectralRegularisation.Implementation.RootSeedPrefixPropertiesWork
public import SpectralRegularisation.Implementation.SeedOriginalSuffixExecutionWork

@[expose] public section

/-! Every raw input obligation of the fixed actual suffix follows from
the executed initialized prefix. The nodes and triangular diagonal are
actual stored words; no eigenbasis, unit or nonzero-divisor oracle is added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixSuffixInputs
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAComplexSelectionMemory NLARootSeedPrefixJitter NLARootSeedPrefixJitterDimensions

theorem actual_dimension {q R : ℕ} {initial coefficient boundary : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient boundary) :
    boundary.indices 0=initial.indices 0 := (NLARootSeedPrefixProperties.actual_parameters h).1

theorem actual_spans {q R : ℕ} {initial coefficient boundary : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient boundary) :
    boundary.indices 91080+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91081+2*boundary.indices 0 ≤ boundary.indices 31 ∧
      boundary.indices 18+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 17+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91063+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91064+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 := by
  rw [actual_dimension h]
  exact ⟨h.shifted_span,h.values_span,h.spans.2.2.1,h.spans.2.1,h.u_span,h.w_span⟩

theorem actual_divisors {q R : ℕ} {initial coefficient boundary : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient boundary)
    (i j : Fin (boundary.indices 0)) (hij : i < j) :
    word boundary.memory (boundary.indices 91081) j.val-
      word boundary.memory (boundary.indices 91080) (i.val*boundary.indices 0+i.val)≠0 := by
  have hCount := actual_dimension h
  have hInj : Function.Injective (fun j : Fin (boundary.indices 0)=>
      readComplex boundary.memory (boundary.indices 91081) j) :=
    nodes_injective_resize (initial.indices 0) (boundary.indices 0) _ hCount.symm _ h.injective
  have hDiagonal : ∀ i : Fin (boundary.indices 0),
      readComplex boundary.memory (boundary.indices 91081) i=
        readMatrix boundary.memory (boundary.indices 91080) (boundary.indices 0) i i :=
    nodes_diagonal_resize (initial.indices 0) (boundary.indices 0) _ _ hCount.symm _ h.values_diagonal
  intro hz
  have he : readComplex boundary.memory (boundary.indices 91081) j=
      readMatrix boundary.memory (boundary.indices 91080) (boundary.indices 0) i i := by
    simpa only [word,readComplex,readMatrix,NLAMatrixBlockGather.complexWord,Nat.mul_comm] using sub_eq_zero.mp hz
  have hji := hInj (he.trans (hDiagonal i).symm)
  exact (ne_of_gt hij) hji

theorem suffix_from_prefix_correct (q R iq iR : ℕ) (kernel : Program) (C : ℝ)
    (hq : 2 ≤ iq) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel iq iR 3 C)
    (initial coefficient boundary : MachineState) (hn : 2 ≤ initial.indices 0)
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient boundary) :
    ∃ ticks final,execute (NLASeedOriginalSuffixProgram.suffixProgram iq iR kernel) ticks
        {boundary with pc:=0}=some final ∧
      Halted (NLASeedOriginalSuffixProgram.suffixProgram iq iR kernel) final ∧
      final.pc=NLASeedOriginalSuffixProgram.size iq iR kernel ∧
      (ticks:ℝ) ≤ (C+900)*((initial.indices 0:ℝ)+1)^3 ∧
      NLASeedOriginalSuffix.Result iq iR boundary final := by
  have hs := actual_spans h
  have hCount := actual_dimension h
  obtain ⟨ticks,final,he,hh,hpc,hClock,hSuffix⟩ := NLASeedOriginalSuffix.suffixProgram_correct
    iq iR kernel C hq hC hBackend {boundary with pc:=0} rfl
      (by simpa only [hCount] using hn) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
      (fun i j hij => actual_divisors h i j hij)
  exact ⟨ticks,final,he,hh,hpc,by simpa only [hCount] using hClock,
    hSuffix.pc_transfer boundary.pc final.pc⟩

end NLARootSeedPrefixSuffixInputs
end
