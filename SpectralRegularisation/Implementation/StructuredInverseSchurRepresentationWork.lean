module

public import SpectralRegularisation.Implementation.StructuredInverseSchurModelWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurSetupWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurLiveCallWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurRepresentation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurLiveCall
open NLASkinnyDenseSetup (readRect_low_frame)

/-- A derived intermediate invariant, never a runtime input to the final
Schur routine. The actual allocator/live trace below establishes it. -/
structure LiveValues (d : Data) (original : ℕ → ℝ) (s : MachineState) : Prop where
  left_eq : readRect s.memory (leftFactor d) d.n d.w = LU d original
  right_eq : readRect s.memory (rightFactor d) d.w d.n = RV d original
  u_eq : readRect s.memory (schurU d) d.n d.w = US d original
  v_eq : readRect s.memory (schurV d) d.w d.n = VS d original
  source_memory : ∀ x, x < d.base → s.memory x = original x

theorem LiveValues.transfer (d : Data) (original : ℕ → ℝ) (s t : MachineState)
    (h : LiveValues d original s) (stop : ℕ) (hStop : upperSolve d ≤ stop)
    (hm : ∀ x, x < stop → t.memory x = s.memory x) : LiveValues d original t := by
  have hEnds : leftFactor d+thinWords d ≤ stop ∧ rightFactor d+thinWords d ≤ stop ∧
      schurU d+thinWords d ≤ stop ∧ schurV d+thinWords d ≤ stop ∧ d.base ≤ stop := by
    simp only [upperSolve,schurV,schurU,rightFactor,leftFactor] at *
    omega
  constructor
  · rw [readRect_low_frame s.memory t.memory (leftFactor d) d.n d.w stop
      (by simpa only [thinWords] using hEnds.1) hm]
    exact h.left_eq
  · rw [readRect_low_frame s.memory t.memory (rightFactor d) d.w d.n stop
      (by simpa only [thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hEnds.2.1) hm]
    exact h.right_eq
  · rw [readRect_low_frame s.memory t.memory (schurU d) d.n d.w stop
      (by simpa only [thinWords] using hEnds.2.2.1) hm]
    exact h.u_eq
  · rw [readRect_low_frame s.memory t.memory (schurV d) d.w d.n stop
      (by simpa only [thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hEnds.2.2.2.1) hm]
    exact h.v_eq
  · intro x hx;exact (hm x (hx.trans_le hEnds.2.2.2.2)).trans (h.source_memory x hx)

theorem LiveValues.nodes (d : Data) (original : ℕ → ℝ) (s : MachineState)
    (h : LiveValues d original s) (hLayout : Layout d) :
    leftValues d s.memory = leftValues d original ∧ rightValues d s.memory = rightValues d original := by
  have hNodes := hLayout.2.2.2.2.2.2.2.2
  constructor
  · funext i
    exact NLAStoredStructuredProductRoot.nodeWord_low_frame d.n d.leftNodes d.base original s.memory hNodes.1 h.source_memory i
  · funext i
    exact NLAStoredStructuredProductRoot.nodeWord_low_frame d.n d.rightNodes d.base original s.memory hNodes.2 h.source_memory i

theorem allocation_live_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ticks final, ChainExecution [program allocationArguments,NLALiveSchurUpdateProgram.liveProgram scheme] s ticks final ∧
      ticks ≤ allocationArguments.length+NLALiveSchurUpdateProgram.liveClock q R (liveData d)+2 ∧
      Caches d final ∧ LiveValues d s.memory final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨allocated,hAllocation,hCache,hOld,hLeft,hRight,hmA,hrA,hiA⟩ := allocation_trace d s h
  obtain ⟨tl,final,heL,htL,hU,hV,hL,hR,hFinal,hmL,hiL,hrL⟩ := live_call scheme hq d allocated hCache hOld hLeft hRight
  rw [hmA] at hU hV hL hR hmL
  have hAll := NLAMatrixLinearForms.chainExecution_append hAllocation heL
  refine ⟨allocationArguments.length+1+tl,final,?_,by omega,hFinal,
    ⟨hL,hR,hU,hV,by intro x hx;exact hmL x (Or.inl hx)⟩,hmL,?_,?_⟩
  · simpa only [List.cons_append,List.nil_append] using hAll
  · intro i hi;exact (hiL i (by omega)).trans (hiA i hi)
  · intro i hi;exact (hrL i hi).trans (congrFun hrA i)

end NLAStructuredInverseSchurRepresentation
