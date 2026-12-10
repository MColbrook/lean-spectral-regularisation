module

public import SpectralRegularisation.Implementation.BrentKungProductCallsWork
public import SpectralRegularisation.Implementation.BrentKungAccumulationCallsWork
public import SpectralRegularisation.Implementation.BrentKungOutputCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungLoopData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungBlockMemory NLABrentKungBlockProduct NLAMatrixMemoryRefinement

def fixedIndices : List ℕ := [9000,9001,9002,9003,9004,9005,9011,9013,9014,9015,9017,9020]

structure LayoutData (backend : UniformBackend) (k e a b output arena : ℕ) (s : MachineState) : Prop where
  side : s.indices 9000=k
  inner : s.indices 9001=e
  leftSource : s.indices 9002=a
  rightSource : s.indices 9003=b
  output_eq : s.indices 9004=output
  arena_eq : s.indices 9005=arena
  square : s.indices 9011=k*k
  left : s.indices 9013=leftPointer k arena
  right : s.indices 9014=rightPointer k arena
  product : s.indices 9015=productPointer k arena
  one : s.indices 9017=1
  workspace : s.indices 9020=workspaceEnd backend k arena

theorem LayoutData.transfer {backend : UniformBackend} {k e a b output arena : ℕ} {s t : MachineState}
    (h : LayoutData backend k e a b output arena s)
    (hIndices : ∀ i∈fixedIndices, t.indices i=s.indices i) : LayoutData backend k e a b output arena t := by
  exact ⟨(hIndices 9000 (by decide)).trans h.side,(hIndices 9001 (by decide)).trans h.inner,
    (hIndices 9002 (by decide)).trans h.leftSource,(hIndices 9003 (by decide)).trans h.rightSource,
    (hIndices 9004 (by decide)).trans h.output_eq,(hIndices 9005 (by decide)).trans h.arena_eq,
    (hIndices 9011 (by decide)).trans h.square,(hIndices 9013 (by decide)).trans h.left,
    (hIndices 9014 (by decide)).trans h.right,(hIndices 9015 (by decide)).trans h.product,
    (hIndices 9017 (by decide)).trans h.one,(hIndices 9020 (by decide)).trans h.workspace⟩

theorem LayoutData.transfer_high {backend : UniformBackend} {k e a b output arena : ℕ} {s t : MachineState}
    (h : LayoutData backend k e a b output arena s) (hIndices : ∀ i, 9000 ≤ i → t.indices i=s.indices i) :
    LayoutData backend k e a b output arena t := by
  apply h.transfer
  intro i hi
  have hBound : ∀ j∈fixedIndices, 9000 ≤ j := by decide
  exact hIndices i (hBound i hi)

theorem LayoutData.advance {backend : UniformBackend} {k e a b output arena : ℕ} {s : MachineState}
    (h : LayoutData backend k e a b output arena s) :
    LayoutData backend k e a b output arena (prepared backend 13 3 advanceAssignments s) := by
  apply h.transfer
  intro i hi
  apply prepared_index_frame
  simp [advanceAssignments,destination]
  simp [fixedIndices] at hi
  omega

structure LoopInvariant (initial : MachineState) (backend : UniformBackend)
    (k e a b output arena chunk : ℕ) (s : MachineState) : Prop where
  layout : LayoutData backend k e a b output arena s
  offset : s.indices 9016=chunk*k
  count : s.indices 9018=chunk
  accumulated : readMatrix s.memory arena k=
    cumulative (readRect initial.memory a k e) (readRect initial.memory b e k) chunk
  memory : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → s.memory x=initial.memory x
  indices : ∀ i, 9050 ≤ i → s.indices i=initial.indices i
  registers : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem LoopInvariant.left_source {initial s : MachineState} {backend : UniformBackend}
    {k e a b output arena chunk : ℕ} (h : LoopInvariant initial backend k e a b output arena chunk s)
    (hSeparate : a+2*k*e ≤ arena) : readRect s.memory a k e=readRect initial.memory a k e := by
  apply readRect_frame
  intro x hLow hHigh
  exact h.memory x (Or.inl (hHigh.trans_le hSeparate))

theorem LoopInvariant.right_source {initial s : MachineState} {backend : UniformBackend}
    {k e a b output arena chunk : ℕ} (h : LoopInvariant initial backend k e a b output arena chunk s)
    (hSeparate : b+2*e*k ≤ arena) : readRect s.memory b e k=readRect initial.memory b e k := by
  apply readRect_frame
  intro x hLow hHigh
  exact h.memory x (Or.inl (hHigh.trans_le hSeparate))

theorem local_slot_bounds (backend : UniformBackend) (k arena : ℕ) :
    arena+2*k*k=leftPointer k arena ∧
    leftPointer k arena+2*k*k=rightPointer k arena ∧
    rightPointer k arena+2*k*k=productPointer k arena ∧
    productPointer k arena+2*k*k ≤ workspaceEnd backend k arena := by
  have hC : 8 ≤ arenaCoefficient backend := by unfold arenaCoefficient;omega
  have hMul := Nat.mul_le_mul_right (k*k) hC
  constructor
  · unfold leftPointer tileWords
    ring
  constructor
  · unfold rightPointer tileWords
    ring
  constructor
  · unfold productPointer tileWords
    ring
  · have hLast : productPointer k arena+2*k*k=arena+8*(k*k) := by
      unfold productPointer rightPointer leftPointer tileWords
      ring
    rw [hLast]
    unfold workspaceEnd
    omega

theorem frame_of_local (before after : ℕ → ℝ) (arena finish destination words : ℕ)
    (hLower : arena ≤ destination) (hUpper : destination+words ≤ finish)
    (hMemory : ∀ x, (x < destination ∨ destination+words ≤ x) → after x=before x) :
    ∀ x, (x < arena ∨ finish ≤ x) → after x=before x := by
  intro x hx
  apply hMemory
  rcases hx with hLow|hHigh
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem frame_of_square (backend : UniformBackend) (k arena : ℕ) (hk : 0 < k)
    (before after : ℕ → ℝ)
    (hMemory : ∀ x, (x < productPointer k arena ∨ productPointer k arena+2*k*k ≤ x) →
      (x < NLAMatrixRootSetup.rawEnd k (leftPointer k arena) (rightPointer k arena) (productPointer k arena) ∨
       NLAUniformMatrixRoot.workspaceEnd backend.radix backend.rank k
         (leftPointer k arena) (rightPointer k arena) (productPointer k arena) ≤ x) → after x=before x) :
    ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → after x=before x := by
  have hSlots := local_slot_bounds backend k arena
  have hWork := square_workspace_le backend k arena hk
  intro x hx
  rcases hx with hLow|hHigh
  · apply hMemory x (Or.inl (by omega))
    apply Or.inl
    rw [square_rawEnd]
    omega
  · exact hMemory x (Or.inr (by omega)) (Or.inr (hWork.trans hHigh))

end NLABrentKungLoopData
