module

public import SpectralRegularisation.Implementation.BrentKungTraceRateExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceBackend
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLAUniformMatrixRoot NLAUniformMatrixScheduler NLAMatrixRootSetup

/-- The fixed rational scheme is selected from the checked exact-rank theorem.
No numerical radix/rank literal is asserted: both witnesses are fixed before
runtime dimensions. The strict rank gap is retained explicitly. -/
theorem exists_backend_with_rank_gap :
    ∃ backend : UniformBackend,
      (backend.rank:ℝ)<(backend.radix:ℝ)^backend.exponent := by
  obtain ⟨q,R,hq,hRankSq,hGap,⟨scheme⟩⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  have hRank : q*q≤R := by simpa only [pow_two] using hRankSq
  obtain ⟨ω,hωPositive,hω,hNewGap⟩ := exists_positive_rank_exponent q R (119/50:ℝ) hq hRank hGap
  obtain ⟨C,hC,hClock⟩ := rootClock_exponent_bound q R ω hq hRank hNewGap
  have hOffset : (rootProgram scheme).length-1=programSize (rootSources scheme) := by
    simp only [rootProgram,List.length_append,List.length_singleton,chainCode_length,programSize,Nat.add_sub_cancel]
  let backend : UniformBackend := {
    radix := q
    rank := R
    radix_ge_two := hq
    rank_ge_square := hRank
    scheme := scheme
    exponent := ω
    exponent_positive := hωPositive
    exponent_below_238 := hω
    constant := C
    constant_positive := hC
    program := rootProgram scheme
    program_eq := rfl
    program_length := rootProgram_length scheme
    standalone := by
      intro n a b output s hpc hN hA hB hOutput
      obtain ⟨ticks,final,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
        rootProgram_correct scheme hq n a b output s hpc hN hA hB hOutput
      have hTicks : (ticks:ℝ)≤(rootClock q R n:ℝ) := by exact_mod_cast ht
      exact ⟨ticks,final,he,hh,hp.trans hOffset.symm,hValue,hTicks.trans (hClock n),hMemory,hIndices,hRegisters⟩
    caller := by
      intro before after stop n a b output s hpc hN hA hB hOutput
      obtain ⟨ticks,final,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
        rootProgram_in_caller scheme hq before after stop n a b output s hpc hN hA hB hOutput
      have hTicks : (ticks:ℝ)≤(rootClock q R n:ℝ) := by exact_mod_cast ht
      exact ⟨ticks,final,he,hh,by simpa only [hOffset] using hp,hValue,hTicks.trans (hClock n),hMemory,hIndices,hRegisters⟩ }
  exact ⟨backend,hNewGap⟩

end NLABrentKungTraceBackend
