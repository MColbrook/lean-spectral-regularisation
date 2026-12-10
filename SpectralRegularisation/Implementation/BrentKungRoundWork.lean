module

public import SpectralRegularisation.Implementation.BrentKungInitializationWork

@[expose] public section

noncomputable section
namespace NLABrentKungRound
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungBlockMemory NLABrentKungBlockProduct NLABrentKungLoopData
open NLABrentKungGatherCalls NLABrentKungProductCalls NLABrentKungAccumulationCalls
open NLABrentKungInitialization NLAMatrixMemoryRefinement

theorem preserve_invariant {initial s t : MachineState} {backend : UniformBackend}
    {k e a b output arena chunk : ℕ} (h : LoopInvariant initial backend k e a b output arena chunk s)
    (hAccumulator : readMatrix t.memory arena k=readMatrix s.memory arena k)
    (hMemory : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → t.memory x=s.memory x)
    (hIndices : ∀ i, 9000 ≤ i → t.indices i=s.indices i)
    (hRegisters : ∀ i, 32 ≤ i → t.registers i=s.registers i) :
    LoopInvariant initial backend k e a b output arena chunk t := by
  exact ⟨h.layout.transfer_high hIndices,(hIndices 9016 (by decide)).trans h.offset,
    (hIndices 9018 (by decide)).trans h.count,hAccumulator.trans h.accumulated,
    fun x hx => (hMemory x hx).trans (h.memory x hx),
    fun i hi => (hIndices i (by omega)).trans (h.indices i hi),
    fun i hi => (hRegisters i hi).trans (h.registers i hi)⟩

/-- One complete taken guard and ordinary chunk round. The square product,
all padding, scalar reload, accumulation and counter updates are executed. -/
theorem round_trace (initial : MachineState) (backend : UniformBackend)
    (k e a b output arena chunk : ℕ) (hk : 0 < k)
    (hA : a+2*k*e ≤ arena) (hB : b+2*e*k ≤ arena)
    (s : MachineState) (hpc : s.pc=address backend 3)
    (h : LoopInvariant initial backend k e a b output arena chunk s) (hLess : chunk*k < e) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend 3 ∧
      (ticks:ℝ) ≤ backend.constant*((max 1 k:ℕ):ℝ)^backend.exponent+78*((k*k:ℕ):ℝ)+61 ∧
      LoopInvariant initial backend k e a b output arena (chunk+1) final := by
  have hSlots := local_slot_bounds backend k arena
  have hLeftLow : arena ≤ leftPointer k arena := by omega
  have hRightLow : arena ≤ rightPointer k arena := by omega
  have hProductLow : arena ≤ productPointer k arena := by omega
  have hLeftEnd : leftPointer k arena+2*k*k ≤ workspaceEnd backend k arena := by omega
  have hRightEnd : rightPointer k arena+2*k*k ≤ workspaceEnd backend k arena := by omega
  let g : MachineState := {s with pc := address backend 4}
  have hGuard : execute (rootProgram backend) 1 s=some g := by
    simpa only [h.offset,h.layout.inner,if_pos hLess] using guard_execute backend s hpc
  obtain ⟨tl,l,hLRun,hLPc,hLClock,hLValue,hLMemory,hLIndices,hLRegisters⟩ :=
    left_gather_trace backend k e a (leftPointer k arena) chunk g rfl h.layout.side h.layout.inner
      h.layout.leftSource h.layout.left h.offset (hA.trans hLeftLow)
  have hLAccumulator : readMatrix l.memory arena k=readMatrix s.memory arena k :=
    NLAMatrixPaddingMemory.readMatrix_low_frame s.memory l.memory arena k (leftPointer k arena)
      hSlots.1.le (fun x hx => hLMemory x (Or.inl hx))
  have hLGlobal : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → l.memory x=s.memory x :=
    frame_of_local s.memory l.memory arena (workspaceEnd backend k arena) (leftPointer k arena)
      (2*k*k) hLeftLow hLeftEnd hLMemory
  have hl : LoopInvariant initial backend k e a b output arena chunk l :=
    preserve_invariant h hLAccumulator hLGlobal hLIndices hLRegisters
  change readMatrix l.memory (leftPointer k arena) k=
    leftBlock (readRect s.memory a k e) chunk at hLValue
  rw [h.left_source hA] at hLValue
  obtain ⟨tr,r,hRRun,hRPc,hRClock,hRValue,hRMemory,hRIndices,hRRegisters⟩ :=
    right_gather_trace backend k e b (rightPointer k arena) chunk l hLPc hl.layout.side hl.layout.inner
      hl.layout.rightSource hl.layout.right hl.offset (hB.trans hRightLow)
  have hRAccumulator : readMatrix r.memory arena k=readMatrix l.memory arena k :=
    NLAMatrixPaddingMemory.readMatrix_low_frame l.memory r.memory arena k (rightPointer k arena)
      (by omega) (fun x hx => hRMemory x (Or.inl hx))
  have hRGlobal : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → r.memory x=l.memory x :=
    frame_of_local l.memory r.memory arena (workspaceEnd backend k arena) (rightPointer k arena)
      (2*k*k) hRightLow hRightEnd hRMemory
  have hr : LoopInvariant initial backend k e a b output arena chunk r :=
    preserve_invariant hl hRAccumulator hRGlobal hRIndices hRRegisters
  have hLeftR : readMatrix r.memory (leftPointer k arena) k=
      leftBlock (readRect initial.memory a k e) chunk :=
    (NLAMatrixPaddingMemory.readMatrix_low_frame l.memory r.memory (leftPointer k arena) k
      (rightPointer k arena) hSlots.2.1.le (fun x hx => hRMemory x (Or.inl hx))).trans hLValue
  rw [hl.right_source hB] at hRValue
  obtain ⟨tq,q,hQRun,hQPc,hQClock,hQValue,hQMemory,hQIndices,hQRegisters⟩ :=
    square_product_trace backend k (leftPointer k arena) (rightPointer k arena) (productPointer k arena)
      r hRPc hr.layout.side hr.layout.left hr.layout.right hr.layout.product
  have hRawEnd : productPointer k arena ≤ NLAMatrixRootSetup.rawEnd k
      (leftPointer k arena) (rightPointer k arena) (productPointer k arena) := by
    have hc := (NLAMatrixRootSetup.rawEnd_covers k (leftPointer k arena)
      (rightPointer k arena) (productPointer k arena)).2.2
    omega
  have hQAccumulator : readMatrix q.memory arena k=readMatrix r.memory arena k :=
    NLAMatrixPaddingMemory.readMatrix_low_frame r.memory q.memory arena k (productPointer k arena)
      (by omega) (fun x hx => hQMemory x (Or.inl hx) (Or.inl (hx.trans_le hRawEnd)))
  have hQGlobal : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → q.memory x=r.memory x :=
    frame_of_square backend k arena hk r.memory q.memory hQMemory
  have hq : LoopInvariant initial backend k e a b output arena chunk q :=
    preserve_invariant hr hQAccumulator hQGlobal hQIndices hQRegisters
  have hProduct : readMatrix q.memory (productPointer k arena) k=
      contribution (readRect initial.memory a k e) (readRect initial.memory b e k) chunk := by
    rw [hQValue,hLeftR,hRValue]
    rfl
  have hAccumSeparate : arena+2*(k*k) ≤ productPointer k arena := by
    have hSeparate : arena+2*k*k ≤ productPointer k arena := by omega
    simpa only [Nat.mul_assoc] using hSeparate
  obtain ⟨tu,u,hURun,hUPc,hUClock,hUValue,hUMemory,hUIndices,hURegisters⟩ :=
    accumulation_trace backend k (productPointer k arena) arena q hQPc hq.layout.square
      hq.layout.product hq.layout.arena_eq hAccumSeparate
  have hUAccumulator : readMatrix u.memory arena k=
      cumulative (readRect initial.memory a k e) (readRect initial.memory b e k) (chunk+1) := by
    rw [hUValue,hq.accumulated,hProduct,cumulative_succ]
  have hUGlobal : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) → u.memory x=q.memory x :=
    frame_of_local q.memory u.memory arena (workspaceEnd backend k arena) arena (2*(k*k))
      le_rfl (by nlinarith only [hSlots.1,hSlots.2.1,hSlots.2.2.1,hSlots.2.2.2]) hUMemory
  let final := prepared backend 13 3 advanceAssignments u
  have hAdvance : execute (rootProgram backend) 3 u=some final :=
    setup_execute backend 13 3 advanceAssignments (by decide) rfl u hUPc
  have hUFixed : LayoutData backend k e a b output arena u := hq.layout.transfer_high hUIndices
  have hUOffset : u.indices 9016=chunk*k := (hUIndices 9016 (by decide)).trans hq.offset
  have hUCount : u.indices 9018=chunk := (hUIndices 9018 (by decide)).trans hq.count
  obtain ⟨hOffsetF,hCountF⟩ := advance_values backend u
  have hFinal : LoopInvariant initial backend k e a b output arena (chunk+1) final := by
    refine ⟨hUFixed.advance,?_,?_,?_,?_,?_,?_⟩
    · rw [hOffsetF,hUOffset,hUFixed.side,Nat.add_mul,Nat.one_mul]
    · rw [hCountF,hUCount,hUFixed.one]
    · rw [prepared_memory]
      exact hUAccumulator
    · intro x hx
      exact (congrFun (prepared_memory backend 13 3 advanceAssignments u) x).trans
        ((hUGlobal x hx).trans (hq.memory x hx))
    · intro i hi
      exact (prepared_above backend 13 3 9050 advanceAssignments u
        (by simp [advanceAssignments,destination]) i hi).trans
        ((hUIndices i (by omega)).trans (hq.indices i hi))
    · intro i hi
      exact (congrFun (prepared_registers backend 13 3 advanceAssignments u) i).trans
        ((hURegisters i hi).trans (hq.registers i hi))
  refine ⟨1+(tl+(tr+(tq+(tu+3)))),final,?_,rfl,?_,hFinal⟩
  · rw [execute_add,hGuard,Option.bind_some,execute_add,hLRun,Option.bind_some,
      execute_add,hRRun,Option.bind_some,execute_add,hQRun,Option.bind_some,
      execute_add,hURun,Option.bind_some,hAdvance]
  · have hLc : (tl:ℝ) ≤ 28*((k*k:ℕ):ℝ)+18 := by
      have hc : tl ≤ 28*(k*k)+18 := by simpa only [Nat.mul_assoc] using hLClock
      exact_mod_cast hc
    have hRc : (tr:ℝ) ≤ 28*((k*k:ℕ):ℝ)+18 := by
      have hc : tr ≤ 28*(k*k)+18 := by simpa only [Nat.mul_assoc] using hRClock
      exact_mod_cast hc
    have hUc : (tu:ℝ) ≤ 22*((k*k:ℕ):ℝ)+14 := by exact_mod_cast hUClock
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linarith only [hLc,hRc,hQClock,hUc]

end NLABrentKungRound
