module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionPreludeWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionFrameWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionReferenceWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionThresholdWork

@[expose] public section

/-! Actual cache/threshold boundary. The current reference is transported
from the normalized seed, before any old-pole perturbation. Both threshold
divisions are justified by the produced radius. No parameter/reference/
statistics or phase-choice record is an additional raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

structure ThresholdState (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (p : Parameters) (normalized s : MachineState) : Prop where
  scalar : ScalarFields n delta s
  parameters : ParameterWords n delta s p
  reference : Reference n A delta p s
  memory : s.memory=normalized.memory
  frontier : s.indices 31=normalized.indices 31
  cached_n : s.indices 120000=n
  cached_b : s.indices 120001=normalized.indices 91086
  cached_x : s.indices 120002=normalized.indices 91088
  cached_w : s.indices 120003=normalized.indices 91089
  cached_nodes : s.indices 120004=normalized.indices 91081
  cached_frontier : s.indices 120005=normalized.indices 31
  input_x : s.indices 15=s.indices 120002
  input_w : s.indices 16=s.indices 120003
  zero : s.indices 120090=0
  one : s.indices 120091=1
  two : s.indices 120092=2
  radius : s.registers 114000=p.radius
  threshold : s.registers 114001=if n<1048576 then Qterm p else Q p
  allowed_bad : s.indices 114004=if n<1048576 then 0 else s.indices 107700

theorem threshold_from_radius {n : ℕ} {A : CMatrix n} {delta : ℝ}
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta<1/2)
    {seed normalized phase radius : MachineState}
    (c : NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized)
    (hp : NLARootPhaseParameters.Result (policyInput normalized) phase)
    (hr : NLARootPaperDyadicRadius.Result {phase with pc:=0} radius) :
    ∃ (p : Parameters) (final : MachineState),
      execute thresholdProgram 10 {cached radius with pc:=0}=some final ∧
      Halted thresholdProgram final ∧ ThresholdState n A delta p normalized final ∧
      (∀ j : ℤ,((2:ℝ)^j)^2 ≤ delta^2*(paperM n 0:ℝ)/
        ((2:ℝ)^40*(n:ℝ)^2*(p.L:ℝ)) → (2:ℝ)^j ≤ p.radius) := by
  have hScalar:=phase_radius_scalar_fields c hp hr
  obtain ⟨p,hWords,hLargest,hH⟩:=parameters_from_radius n A delta hn hd hu phase radius hScalar hr
  obtain ⟨hMemory,hDelta,hFrame⟩:=phase_radius_frames hp hr
  have hStrong:=strong_scalar_fields c
  have f:=NLARootSeedLiteralPrefix.literal_input_fields n A delta
  have hRef0 : Reference n A delta p (cached normalized) := by
    have q:=reference_of_strong c p (by simpa only [f.2.1] using hWords.1)
      (by simpa only [f.2.2.2.1] using hWords.2.2.1) hH
    rw [NLARootSeedLiteralPrefix.literal_input_matrix,f.2.2.2.1] at q
    exact q
  have hCacheMemory : (cached radius).memory=normalized.memory :=
    (setters_memory_reals radius).1.trans hMemory
  have hCacheFrontier : (cached radius).indices 31=normalized.indices 31 :=
    (cache_frame radius 31 (by decide) (by decide) (Or.inl (by decide))).trans
      (hFrame 31 (Or.inl (by decide)))
  have hVal (d i : ℕ) (hm : (d,i)∈cacheMap) (hi : i<107700) :
      (cached radius).indices d=normalized.indices i :=
    (cache_values radius d i hm).trans (hFrame i (Or.inl hi))
  have hRefCache : Reference n A delta p (cached radius) := by
    apply hRef0.transfer _ _ _
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact (cache_frame radius 0 (by decide) (by decide) (Or.inl (by decide))).trans
          ((hFrame 0 (Or.inl (by decide))).trans
            (cache_frame normalized 0 (by decide) (by decide) (Or.inl (by decide))).symm)
      · exact (hVal 120001 91086 (by simp [cacheMap]) (by decide)).trans
          (cache_values normalized 120001 91086 (by simp [cacheMap])).symm
      · exact (hVal 120002 91088 (by simp [cacheMap]) (by decide)).trans
          (cache_values normalized 120002 91088 (by simp [cacheMap])).symm
      · exact (hVal 120003 91089 (by simp [cacheMap]) (by decide)).trans
          (cache_values normalized 120003 91089 (by simp [cacheMap])).symm
      · exact (hVal 120004 91081 (by simp [cacheMap]) (by decide)).trans
          (cache_values normalized 120004 91081 (by simp [cacheMap])).symm
    · rw [cache_frame normalized 31 (by decide) (by decide) (Or.inl (by decide)),hCacheFrontier]
    · intro a ha
      exact congrFun (hCacheMemory.trans (setters_memory_reals normalized).1.symm) a
  have hCacheScalar:=cache_scalar hScalar
  have hCacheR : (cached radius).registers 106180=radius.registers 106180 :=
    congrFun (setters_memory_reals radius).2.1 106180
  obtain ⟨final,he,hh,hm,hR,hQ,hBad,hI,hReal⟩:=threshold_correct {cached radius with pc:=0} rfl
    (by rw [hCacheR];exact hr.positive) (cache_literals radius).1 (cache_literals radius).2.2
  have hScalarFinal : ScalarFields n delta final := by
    apply hCacheScalar.transfer _ (hReal 90000 (by decide) (by decide) (Or.inl (by decide)))
    intro i hi
    exact hI i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
  have hWordFinal : ParameterWords n delta final p := hWords.transfer
    ((hI 91010 (by decide)).trans (cache_frame radius 91010 (by decide) (by decide) (Or.inl (by decide))))
    ((hReal 106180 (by decide) (by decide) (Or.inl (by decide))).trans hCacheR)
  have hRefFinal : Reference n A delta p final := by
    apply hRefCache.transfer _ _ _
    · intro i hi
      exact hI i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
    · rw [hI 31 (by decide)]
    · intro a ha
      exact congrFun hm a
  have hV (d i : ℕ) (hdi : (d,i)∈cacheMap) (hdest : d≠114004) (hi : i<107700) :
      final.indices d=normalized.indices i := (hI d hdest).trans (hVal d i hdi hi)
  have hInputX : final.indices 15=final.indices 120002 := by
    rw [hI 15 (by decide),hI 120002 (by decide),(cache_basis_inputs radius).1,
      cache_values radius 120002 91088 (by simp [cacheMap])]
  have hInputW : final.indices 16=final.indices 120003 := by
    rw [hI 16 (by decide),hI 120003 (by decide),(cache_basis_inputs radius).2,
      cache_values radius 120003 91089 (by simp [cacheMap])]
  have hHelper : (cached radius).indices 107800=NLARootInitialPhasePolicy.initialDepth n :=
    hCacheScalar.helper_depth
  refine ⟨p,final,he,hh,?_,hLargest⟩
  refine ⟨hScalarFinal,hWordFinal,hRefFinal,hm.trans hCacheMemory,
    (hI 31 (by decide)).trans hCacheFrontier,
    (hV 120000 0 (by simp [cacheMap]) (by decide) (by decide)).trans hStrong.1,
    hV 120001 91086 (by simp [cacheMap]) (by decide) (by decide),
    hV 120002 91088 (by simp [cacheMap]) (by decide) (by decide),
    hV 120003 91089 (by simp [cacheMap]) (by decide) (by decide),
    hV 120004 91081 (by simp [cacheMap]) (by decide) (by decide),
    hV 120005 31 (by simp [cacheMap]) (by decide) (by decide),hInputX,hInputW,
    (hI 120090 (by decide)).trans (cache_literals radius).1,
    (hI 120091 (by decide)).trans (cache_literals radius).2.1,
    (hI 120092 (by decide)).trans (cache_literals radius).2.2,
    hR.trans (hCacheR.trans hWords.2.2.2.2.symm),?_,?_⟩
  · rw [hQ,hHelper,hCacheScalar.dimension,hCacheR,←hWords.2.2.2.2]
    unfold NLARootInitialPhasePolicy.initialDepth Qterm Q M
    rw [hWords.1]
    by_cases hSmall : n<1048576 <;> simp only [if_pos,if_neg,hSmall] <;> norm_num <;> ring
  · rw [hBad,hHelper]
    by_cases hSmall : n<1048576 <;>
      simp only [NLARootInitialPhasePolicy.initialDepth,hSmall,if_pos,if_neg] <;> norm_num
    exact (hI 107700 (by decide)).symm

end NLARootLiteralFirstSelection
end
