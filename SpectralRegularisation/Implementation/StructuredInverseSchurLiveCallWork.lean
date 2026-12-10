module

public import SpectralRegularisation.Implementation.StructuredInverseSchurSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurLiveCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup

def workspaceEnd (q R : ℕ) (d : Data) : ℕ := max (liveEnd d)
  (NLAStructuredSchurUpdateGeometry.workspaceEnd q R (liveData d))

theorem live_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Caches d s)
    (hOld : NLAStructuredSchurUpdateProgram.Inputs (liveData d) s)
    (hLeft : s.indices 2400 = leftFactor d) (hRight : s.indices 2401 = rightFactor d) :
    ∃ ticks final, ChainExecution [NLALiveSchurUpdateProgram.liveProgram scheme] s ticks final ∧
      ticks ≤ NLALiveSchurUpdateProgram.liveClock q R (liveData d)+1 ∧
      readRect final.memory (schurU d) d.n d.w = readRect s.memory d.u2 d.n d.w-
        readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (schurV d) d.w d.n = readRect s.memory d.v2 d.w d.n-
        readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory (leftFactor d) d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (rightFactor d) d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      Caches d final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hSource : NLAStructuredSchurUpdateProgram.Inputs (liveData d) {s with pc := 0} :=
    ⟨hOld.n_eq,hOld.w_eq,hOld.k_eq,hOld.b_eq,hOld.c_eq,hOld.u1_eq,hOld.u2_eq,
      hOld.v1_eq,hOld.v2_eq,hOld.outU_eq,hOld.outV_eq⟩
  have hSeparate : (liveData d).outU+NLAStructuredSchurUpdateProgram.words (liveData d) ≤ (liveData d).outV := le_rfl
  have hOrder : leftFactor d+NLAStructuredSchurUpdateProgram.words (liveData d) ≤ rightFactor d := le_rfl
  have hBefore : rightFactor d+NLAStructuredSchurUpdateProgram.words (liveData d) ≤
      min (liveData d).outU (liveData d).outV := by
    apply le_min
    · exact le_rfl
    · change schurU d ≤ schurU d+thinWords d
      exact Nat.le_add_right _ _
  obtain ⟨t,final,he,hh,hpc,ht,hU,hV,hL,hR,hOldFinal,hLow,hm,hi,hr⟩ :=
    NLALiveSchurUpdateRoot.liveProgram_correct scheme hq (liveData d) (leftFactor d) (rightFactor d)
      {s with pc := 0} rfl hSource hLeft hRight (Or.inl hSeparate) hOrder hBefore
  refine ⟨t+1+0,final,ChainExecution.cons _ [] s final final t 0 he hh (ChainExecution.nil final),
    by omega,hU,hV,hL,hR,Caches.transfer d h (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hLow x hx
    · have hEnd : liveEnd d ≤ x := (le_max_left _ _).trans hx
      have hWork : NLAStructuredSchurUpdateGeometry.workspaceEnd q R (liveData d) ≤ x :=
        (le_max_right _ _).trans hx
      have hEnds : leftFactor d+thinWords d ≤ x ∧ rightFactor d+thinWords d ≤ x ∧
          schurU d+thinWords d ≤ x ∧ schurV d+thinWords d ≤ x := by
        simp only [liveEnd,schurBase,correction,lowerSolve,upperSolve,schurV,schurU,rightFactor,leftFactor] at *
        omega
      exact hm x (Or.inr hEnds.1) (Or.inr hEnds.2.1) (Or.inr hEnds.2.2.1) (Or.inr hEnds.2.2.2) (Or.inr hWork)
  · intro i hi';exact hi i (by omega)
  · intro i hi';exact hr i (by omega)

end NLAStructuredInverseSchurLiveCall
