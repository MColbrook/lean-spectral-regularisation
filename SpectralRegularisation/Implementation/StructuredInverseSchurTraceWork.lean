module

public import SpectralRegularisation.Implementation.StructuredInverseSchurSubtractionWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation
  NLAStructuredInverseSchurUpper NLAStructuredInverseSchurLower NLAStructuredInverseSchurCorrection
  NLAStructuredInverseSchurSubtraction

def workspaceEnd (q R : ℕ) (d : Data) : ℕ := max (liveEnd d)
  (max (NLAStructuredInverseSchurLiveCall.workspaceEnd q R d)
    (max (disjointEnd q R (upperData d))
      (max (disjointEnd q R (lowerData d)) (correctionEnd q R d))))

theorem schur_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect s.memory d.k d.n d.n*M = 1) (hMK : M*readRect s.memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d s.memory M)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (rightValues d s.memory)) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ schurClock q R d ∧
      readRect final.memory (schurBase d) d.n d.n = S d s.memory ∧
      readRect final.memory (upperSolve d) d.n d.n = P d s.memory ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d s.memory ∧
      readRect final.memory (correction d) d.n d.n = Q d s.memory*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧ LiveValues d s.memory final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t0,live,he0,ht0,hCache0,hLive0,hm0,hi0,hr0⟩ := allocation_live_trace scheme hq d s h
  obtain ⟨tu,upper,heU,htU,hP1,hCache1,hLive1,hmU,hiU,hrU⟩ :=
    upper_trace scheme hq d s.memory live hCache0 hLive0 hLayout M hKM hMK hDisp hApart
  obtain ⟨tl,lower,heL,htL,hQ2,hP2,hCache2,hLive2,hmL,hiL,hrL⟩ :=
    lower_trace scheme hq d s.memory upper hCache1 hLive1 hP1 hLayout M hKM hMK hDisp hApart
  obtain ⟨tc,corrected,heC,htC,hC3,hP3,hQ3,hCache3,hLive3,hmC,hiC,hrC⟩ :=
    correction_trace scheme hq d s.memory lower hCache2 hLive2 hP2 hQ2 hLayout M hKM hMK hDisp hInjective
  obtain ⟨ts,final,heS,htS,hS4,hP4,hQ4,hC4,hCache4,hLive4,hmS,hiS,hrS⟩ :=
    subtraction_trace d s.memory corrected hCache3 hLive3 hLayout hP3 hQ3 hC3
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append he0 heU) heL) heC) heS
  refine ⟨t0+tu+tl+tc+ts,final,?_,?_,hS4,hP4,hQ4,hC4,hCache4,hLive4,?_,?_,?_⟩
  · simpa only [sources,List.cons_append,List.nil_append] using hAll
  · unfold schurClock
    omega
  · intro x hx
    have hBase : d.base ≤ upperSolve d ∧ d.base ≤ lowerSolve d ∧ d.base ≤ correction d ∧ d.base ≤ schurBase d := by
      simp only [schurBase,correction,lowerSolve,upperSolve,schurV,schurU,rightFactor,leftFactor]
      omega
    have hM0 : x < d.base ∨ NLAStructuredInverseSchurLiveCall.workspaceEnd q R d ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
    have hMU : x < upperSolve d ∨ disjointEnd q R (upperData d) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hBase.1)
      · exact Or.inr ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
    have hML : x < lowerSolve d ∨ disjointEnd q R (lowerData d) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hBase.2.1)
      · exact Or.inr ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
    have hMC : x < correction d ∨ correctionEnd q R d ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hBase.2.2.1)
      · exact Or.inr ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
    have hMS : x < schurBase d ∨ liveEnd d ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hBase.2.2.2)
      · exact Or.inr ((le_max_left _ _).trans hx)
    exact (hmS x hMS).trans ((hmC x hMC).trans ((hmL x hML).trans ((hmU x hMU).trans (hm0 x hM0))))
  · intro i hi
    exact (hiS i (by omega)).trans ((hiC i (by omega)).trans ((hiL i (by omega)).trans ((hiU i (by omega)).trans (hi0 i hi))))
  · intro i hi
    exact (hrS i hi).trans ((hrC i hi).trans ((hrL i hi).trans ((hrU i hi).trans (hr0 i hi))))

end NLAStructuredInverseSchurTrace
