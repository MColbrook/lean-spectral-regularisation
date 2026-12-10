module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildModelWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSFirstPrefix
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherSteps NLAStructuredInverseDFSPreparationTrace
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode
  NLAStructuredInverseDFSChildCopyFold NLAStructuredInverseDFSChildModel
open scoped ComplexOrder

def firstPrefixSources : List Program := preparationSources++NLAStructuredInverseDFSChildCopyProgram.sources false

def firstPrefixClock (n w : ℕ) : ℕ := preparationClock n w+NLAStructuredInverseDFSChildCopyProgram.copyClock n w

theorem firstBase_le_child (N n w base : ℕ) : firstBase N n w base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
  dsimp only [NLAStructuredInverseDFSLayout.childBase,secondInverse,firstData,
    NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
    NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
    NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
    NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
    NLAStructuredInverseSchurProgram.leftFactor]
  omega

/-- From only canonical ordinary parent arrays, derive both the retained
parent block representation and the actual first child's full node certificate. -/
theorem first_prefix_trace (n w base : ℕ) (s : MachineState)
    (hCore : CoreInputs (n+n) n w base s) (hInput : NodeInput (n+n) w base s.memory) :
    ∃ ticks final, ChainExecution firstPrefixSources s ticks final ∧ ticks ≤ firstPrefixClock n w ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) final.memory ∧
      Gathered n w base s.memory final.memory ∧ CoreInputs (n+n) n w base final ∧
      CacheValues (n+n) n w base final ∧
      (∀ x, x < inputEnd (n+n) w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t1,ready,he1,ht1,hViews1,hCore1,hCache1,hm1,hiCore1,hi1,hr1⟩ :=
    preparation_trace (n+n) n w base rfl s hCore
  have hG := gathered_of_views n w base s.memory ready.memory hViews1
  have hSource := first_source_certificate n w base s.memory ready.memory hInput hG
    (by intro x hlo hx;exact hm1 x (Or.inl hx))
  obtain ⟨t2,final,he2,ht2,hViews2,hCore2,hCache2,hm2,hiCore2,hi2,hr2⟩ :=
    child_copy_trace (n+n) n w base rfl false ready hCore1 hCache1
  have hChild := copied_node_certificate (n+n) n w base false ready.memory final.memory hSource hViews2
  have hChildLow (x : ℕ) (hx : x < NLAStructuredInverseDFSLayout.childBase (n+n) n w base) :
      final.memory x=ready.memory x := hm2 x (Or.inl hx)
  have hViewsFinal : ∀ step ∈ NLAStructuredInverseDFSGatherSteps.steps,
      readRect final.memory (stepDestination (n+n) n w base step) (stepRows n w step) n =
        NLAStructuredInverseDFSGatherCall.stridedRect s.memory (stepSource (n+n) n w base step) (stepRows n w step) (n+n) n := by
    intro step hStep
    have hEnd := (step_destination_bounds (n+n) n w base step).2.trans (firstBase_le_child (n+n) n w base)
    rw [NLASkinnyDenseSetup.readRect_low_frame ready.memory final.memory _ _ _
      (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) hEnd hChildLow]
    exact hViews1 step hStep
  have hRaw : inputEnd (n+n) w base ≤ NLAStructuredInverseDFSLayout.childBase (n+n) n w base := by
    have hb := NLAStructuredInverseDFSChildCopySteps.source_before_child (n+n) n w base rfl false 0
    change inputEnd (n+n) w base+2*n*n ≤ NLAStructuredInverseDFSLayout.childBase (n+n) n w base at hb
    omega
  refine ⟨t1+t2,final,NLAMatrixLinearForms.chainExecution_append he1 he2,Nat.add_le_add ht1 ht2,
    hChild,gathered_of_views n w base s.memory final.memory hViewsFinal,hCore2,hCache2,?_,?_,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact (hm2 x (Or.inl (hx.trans_le hRaw))).trans (hm1 x (Or.inl hx))
    · have hStop : firstBase (n+n) n w base ≤ x :=
        (firstBase_le_child (n+n) n w base).trans ((by dsimp [inputEnd,inputNodes,inputV,inputU];omega :
          NLAStructuredInverseDFSLayout.childBase (n+n) n w base ≤
            inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)).trans hx)
      exact (hm2 x (Or.inr hx)).trans (hm1 x (Or.inr hStop))
  · intro i hlo hhi;exact (hiCore2 i hlo (by omega)).trans (hiCore1 i hlo hhi)
  · intro i hlo;exact (hi2 i hlo).trans (hi1 i hlo)
  · intro i hlo;exact (hr2 i hlo).trans (hr1 i hlo)

end NLAStructuredInverseDFSFirstPrefix
