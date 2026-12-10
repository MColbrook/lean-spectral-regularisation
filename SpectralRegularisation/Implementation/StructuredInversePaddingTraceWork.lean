module

public import SpectralRegularisation.Implementation.StructuredInversePaddingFirstWork
public import SpectralRegularisation.Implementation.StructuredInversePaddingSecondWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingTrace
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInversePaddingProgram NLAStructuredInversePaddingFirst NLAStructuredInversePaddingSecond
  NLAStructuredInverseDFSLayout NLAStructuredInverseRawInput NLAStructuredNodeExtensionValues
  NLAStructuredInversePaddingDisplacement NLAStructuredInversePaddingAlgebra NLAIdentityPaddingRefinement

structure Prepared (n N w a u v nodes base : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ) : Prop where
  matrix : readRect after base N N=paddedIdentity n N hN (readRect before a n n)
  left_generator : readRect after (inputU N w base) N w=paddedU n N w hN (readRect before u n w)
  right_generator : readRect after (inputV N w base) w N=paddedV n N w hN (readRect before v w n)
  node_list : nodeList after (inputNodes N w base) N=extendedNodes n N hN (nodeList before nodes n)

theorem Prepared.node_input (n N w a u v nodes base : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ)
    (h : Prepared n N w a u v nodes base hN before after) (hRaw : RawInput n w a u v nodes before) :
    NLAStructuredInverseDFSNodeModel.NodeInput N w base after :=
  padded_node_input n N w a u v nodes base hN before after hRaw
    h.matrix h.left_generator h.right_generator h.node_list

/-- All padded ordinary arrays, including distinct appended nodes, are outputs
of actual fixed subroutines; the original matrix/generator/node promises are
not replaced with prepared-array or execution premises. -/
theorem padding_trace (n N w a u v nodes base : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Inputs n N w a u v nodes base s)
    (hASeparate : a+2*n*n ≤ base) (hUSeparate : u+2*n*w ≤ base)
    (hVSeparate : v+2*w*n ≤ base) (hNodeSeparate : nodes+2*n ≤ base) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ clock n N w ∧
      Caches n N w a u v nodes base final ∧
      Prepared n N w a u v nodes base hN s.memory final.memory ∧
      (∀ x, x<base ∨ finish n N w v base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6800 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tFirst,first,hFirstTrace,htFirst,hFirstCaches,hA,hU,hmFirst,hiFirst,hrFirst⟩ :=
    first_trace n N w a u v nodes base hN s h hASeparate hUSeparate
  obtain ⟨tSecond,final,hSecondTrace,htSecond,hFinalCaches,hV,hNodes,hmSecond,hiSecond,hrSecond⟩ :=
    second_trace n N w a u v nodes base hN first hFirstCaches hNodeSeparate
  have hCombined := NLAMatrixLinearForms.chainExecution_append hFirstTrace hSecondTrace
  rw [List.take_append_drop] at hCombined
  have hPrefix : ∀ x<base, first.memory x=s.memory x := by
    intro x hx
    exact hmFirst x (Or.inl hx)
  have hVSource : readRect first.memory v w n=readRect s.memory v w n :=
    readRect_prefix s.memory first.memory v w n base hVSeparate hPrefix
  have hNodeSource : nodeList first.memory nodes n=nodeList s.memory nodes n :=
    nodeList_prefix s.memory first.memory nodes n base hNodeSeparate hPrefix
  rw [hVSource] at hV
  rw [hNodeSource] at hNodes
  have hAAfter : readRect final.memory base N N=readRect first.memory base N N := by
    apply readRect_prefix first.memory final.memory base N N (inputV N w base)
    · dsimp [inputV,inputU];omega
    · intro x hx
      exact hmSecond x (Or.inl hx)
  have hUAfter : readRect final.memory (inputU N w base) N w=readRect first.memory (inputU N w base) N w := by
    apply readRect_prefix first.memory final.memory (inputU N w base) N w (inputV N w base)
    · dsimp [inputV];omega
    · intro x hx
      exact hmSecond x (Or.inl hx)
  refine ⟨tFirst+tSecond,final,hCombined,?_,hFinalCaches,⟨hAAfter.trans hA,hUAfter.trans hU,hV,hNodes⟩,?_,?_,?_⟩
  · dsimp [clock]
    omega
  · intro x hx
    have hFirstEnd : firstEnd N w base ≤ finish n N w v base := by
      dsimp [firstEnd,finish,inputEnd,inputNodes]
      omega
    have hSecondEnd : secondEnd n N w v base ≤ finish n N w v base := by
      dsimp [secondEnd,finish]
      omega
    have hVStart : base ≤ inputV N w base := by dsimp [inputV,inputU];omega
    have hOutFirst : x<base ∨ firstEnd N w base ≤ x := by omega
    have hOutSecond : x < inputV N w base ∨ secondEnd n N w v base ≤ x := by omega
    exact (hmSecond x hOutSecond).trans (hmFirst x hOutFirst)
  · intro i hi
    exact (hiSecond i (by omega)).trans (hiFirst i hi)
  · intro i hi
    exact (hrSecond i hi).trans (hrFirst i hi)

theorem padding_clock_quadratic (n N w : ℕ) (hN : n ≤ N) (hw : w ≤ N) :
    clock n N w ≤ 2000*(N+1)^2 := by
  have hSide1 : n+w+1 ≤ 2*(N+1) := by omega
  have hSide2 : N+w+1 ≤ 2*(N+1) := by omega
  have hSq1 := Nat.mul_le_mul hSide1 hSide1
  have hSq2 := Nat.mul_le_mul hSide2 hSide2
  have hNW := Nat.mul_le_mul_left N hw
  have hSub := Nat.sub_le N n
  dsimp [clock,NLAStructuredGeneratorColumnProgram.clock]
  nlinarith

end NLAStructuredInversePaddingTrace
