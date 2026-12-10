module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorPreparationWork

@[expose] public section

/-! Actual Norm56, actual positive scale product in REAL106150, and actual
metadata restore. All output words/Gram/norm facts come from these calls. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAVectorProjectionEuclidean NLARootSeedFlatVectorProgram
  NLARootSeedFlatVectorCache NLARootSeedFlatVectorState NLARootSeedFlatVectorSSA
  NLARootSeedFlatVectorAlgebra

def normalizationSources : List Program := [NLAVectorNormalizationProgram.normalizationProgram,
  scalarProgram,program restoreAssignments]

theorem normalization_correct (initial middle : MachineState)
    (hP : NLARootSeedFlatVectorPreparation.Result initial middle) :
    ∃ ticks final,ChainExecution normalizationSources middle ticks final ∧
      ticks ≤ 79*initial.indices 0+135 ∧ NLARootSeedFlatVector.Result initial final := by
  obtain ⟨tN,normalized,heN,hhN,_,htN,hN⟩:=NLAVectorNormalizationRoot.normalizationProgram_correct
    (initial.indices 0) (initial.indices 31) 1 (initial.indices 31+2*initial.indices 0)
      {middle with pc:=0} rfl hP.count hP.source hP.stride hP.output (by decide)
      (Or.inr (by omega)) hP.positive
  have ht : tN ≤ 79*initial.indices 0+106 := by
    simpa only [NLAVectorNormalizationProgram.clock] using htN
  have hCN : Cache initial normalized := hP.cache.transfer (by
    intro i hi;exact hN.indices i (by have hb:=protected_bound i hi;omega))
  have hFN : Frame (initial.indices 31) (initial.indices 31+4*initial.indices 0) middle normalized := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      exact hN.memory a (by rcases ha with ha|ha;left;omega;right;omega)
    · intro i hi
      exact hN.indices i (by unfold StableIndex at hi;omega)
    · intro i hi _;exact hN.reals i hi
  let scaled:=scalarState normalized
  have hCS : Cache initial scaled:=scalar_cache hCN
  have hFS:=scalar_frame (initial.indices 31) (initial.indices 31+4*initial.indices 0) normalized
  obtain ⟨final,heR,hhR,hCR,hFR,hMR,hEqR⟩:=setter_correct initial scaled restoreAssignments (by simp) hCS
  have hValues : final.indices 0=initial.indices 0 ∧ final.indices 4500=initial.indices 4500 ∧
      final.indices 31=initial.indices 31+4*initial.indices 0 ∧
      final.indices 91092=initial.indices 31+2*initial.indices 0 ∧
      final.indices 91093=initial.indices 31+4*initial.indices 0 := by
    rw [hEqR]
    exact restore_values initial {scaled with pc:=0} (hCS.transfer (fun _ _ => rfl))
  rcases hValues with ⟨h0,hBits,hFront,hQ,hEnd⟩
  have hMem : final.memory=normalized.memory := hMR
  have hRegs : final.registers=scaled.registers := by
    rw [hEqR];exact run_reals restoreAssignments {scaled with pc:=0}
  have hScale : final.registers 106150=normalized.registers 70*normalized.registers 78 := by
    rw [hRegs];rfl
  have hPos : 0 < final.registers 106150 := by rw [hScale];exact hN.scale_positive
  have hWords (j : Fin (initial.indices 0)) :
      readComplex final.memory (final.indices 91092) j=(1:ℂ)/((final.registers 106150:ℝ):ℂ) := by
    have hw:=hN.words j j.is_lt
    change readComplex normalized.memory _ _=readComplex middle.memory _ (1*j.val)/_ at hw
    rw [one_mul,hP.ones j j.is_lt] at hw
    simpa only [hQ,hMem,hScale] using hw
  have hSqrt : Real.sqrt (NLAVectorSquaredSumProgram.value (initial.indices 0) 1
      (initial.indices 31+2*initial.indices 0) normalized.memory)=‖NLARootSeedFlatVector.q initial final‖ := by
    rw [value_norm,Real.sqrt_sq (norm_nonneg _)]
    simp only [NLARootSeedFlatVector.q,hQ,hMem]
  have hWindow : (8/9:ℝ) ≤ ‖NLARootSeedFlatVector.q initial final‖ ∧
      ‖NLARootSeedFlatVector.q initial final‖ ≤ 1 := by
    simpa only [hSqrt] using hN.norm_window
  have hFullFrame:=hP.frame.trans (hFN.trans (hFS.trans hFR))
  have heR25 : execute (program restoreAssignments) 25 {scaled with pc:=0}=some final := by
    simpa only [assignment_lengths.2.2] using heR
  refine ⟨tN+1+(1+1+(25+1+0)),final,?_,by omega,?_⟩
  · exact .cons _ _ middle normalized final tN _ heN hhN
      (.cons _ _ normalized scaled final 1 _ (scalar_execute normalized) (scalar_halted normalized)
        (.cons _ [] scaled final final 25 0 heR25 hhR (.nil final)))
  · refine {
      dimension:=h0
      q_pointer:=hQ
      end_pointer:=hEnd
      frontier:=hFront.trans hEnd.symm
      bits:=hBits
      metadata:=?_
      high_indices:=?_
      reals:=hFullFrame.reals
      memory:=?_
      scale_positive:=hPos
      words:=hWords
      real_words:=fun j => (flat_real_words _ _ _ _ hWords j).1
      imaginary_words:=fun j => (flat_real_words _ _ _ _ hWords j).2
      norm_window:=hWindow
      gram_formula:=?_
      gram_window:=gram_window _ hWindow.1 hWindow.2}
    · intro i hi hj h31
      rw [hEqR]
      exact restore_metadata initial {scaled with pc:=0} (hCS.transfer (fun _ _ => rfl)) i hi hj h31
    · intro i hi hout h92 h93
      exact hFullFrame.indices i ⟨hi,hout,h92,h93⟩
    · intro a ha
      exact hFullFrame.memory a (by simpa only [hFront] using ha)
    · exact flat_norm_squared _ _ _ _ hPos hWords

end NLARootSeedFlatVectorExecution
end
