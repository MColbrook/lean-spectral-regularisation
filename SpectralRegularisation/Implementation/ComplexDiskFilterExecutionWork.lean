module

public import SpectralRegularisation.Implementation.ComplexDiskFilterInvariantWork

@[expose] public section

/-! AI whole same-program filter execution. Every row and input read is derived;
the source arrays are ordinary data, with no mask/result/trace/clock input. -/
noncomputable section
namespace NLAComplexDiskFilterExecution
open DeterministicSpectralRegularisation NLAComplexDiskFilterProgram
open NLAComplexDiskFilterRows NLAComplexDiskFilterAlgebra NLAComplexDiskFilterMemory
open NLAComplexDiskFilterInvariant

theorem filterProgram_executes (N B O : ℕ) (value : ℕ → ℂ) (Y : ℂ) (t : ℝ)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=N)
    (hB : s.indices 15=B) (hO : s.indices 16=O)
    (hYRe : s.registers 8=Y.re) (hYIm : s.registers 9=Y.im) (ht : s.registers 10=t)
    (hSep : Disjoint (Set.Ico B (B+2*N)) (Set.Ico O (O+2*N)))
    (hMemory : ∀ i<N, s.memory (B+2*i)=(value i).re ∧ s.memory (B+2*i+1)=(value i).im) :
    ∃ q : ℕ, ∃ u : MachineState, execute filterProgram q s=some u ∧ Halted filterProgram u ∧
      q≤17*N+8 ∧ u.indices 1=(retained value Y t N).length ∧
      Words u.memory O (retained value Y t N) ∧
      (∀ a, a∉Set.Ico O (O+2*(retained value Y t N).length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico B (B+2*N), u.memory a=s.memory a) ∧ u.indices 0=N ∧
      u.indices 15=B ∧ u.indices 16=O ∧
      (∀ r, 8≤r → u.indices r=s.indices r) ∧ (∀ r, 8≤r → u.registers r=s.registers r) := by
  let Inv:=ScanInv B O value Y t s.memory s.registers
  have hBody : ∀ j v, j<N → v.pc=7 → v.indices 2=j → v.indices 0=N →
      v.indices 3=1 → Inv j v → ∃ q u,
      execute filterProgram q {v with pc:=8}=some u ∧ q≤15 ∧ u.pc=23 ∧
      u.indices 2=j ∧ u.indices 0=N ∧ u.indices 3=1 ∧
      Inv (j+1) (countedLoopBump u 2 3 7) := by
    intro j v hj hvpc hvj hvN hvOne hv
    have hRead:=inv_source_read N B O value Y t s.memory s.registers j v hv hj hSep hMemory
    obtain ⟨q,hRun,hq⟩:=row_execute {v with pc:=8} (value j) rfl hvOne hv.two hRead.1 hRead.2
    refine ⟨q,rowComplete {v with pc:=8} (value j),hRun,hq,rowComplete_pc _ _,?_,?_,?_,?_⟩
    · exact (rowComplete_indices_outside _ _ 2 (by decide) (by decide) (by decide) (by decide)).trans hvj
    · exact (rowComplete_indices_outside _ _ 0 (by decide) (by decide) (by decide) (by decide)).trans hvN
    · exact (rowComplete_indices_outside _ _ 3 (by decide) (by decide) (by decide) (by decide)).trans hvOne
    · exact rowComplete_inv B O value Y t s.memory s.registers j _ (inv_pc _ _ _ _ _ _ _ _ v 8 hv)
  let v:=setupState s
  have hInv : Inv 0 v := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [v,setupState,hB]
    · simp [v,setupState,hO,retained]
    · simp [v,setupState,retained]
    · simp [v,setupState]
    · simp [v,setupState,ht]
    · simpa [v,setupState] using hYRe
    · simpa [v,setupState] using hYIm
    · simp [Words,retained]
    · intro a _; rfl
    · intro r hr; simp [v,setupState,Function.update_of_ne (by omega : r≠7)]
  obtain ⟨q,u,hRun,hExit,_,_,_,hFinal,hCost⟩ :=
    countedLoop_execution filterProgram 2 0 3 7 8 23 24 N 15 (by decide) (by decide)
      filterProgram_guard filterProgram_increment Inv hBody N 0 v (by omega) rfl
      (by simp [v,setupState]) (by simp [v,setupState,hN]) (by simp [v,setupState]) hInv
  have hTotal:=NLAComplexArgmax.execute_trans filterProgram 7 q s v u (setup_execute s hpc) hRun
  have hNat:=execute_keeps_large_indices filterProgram 8 _ s u filterProgram_index_writes hTotal
  refine ⟨7+q,u,hTotal,?_,by omega,hFinal.count,hFinal.words,hFinal.outside,?_,?_,?_,?_,hNat,hFinal.highReals⟩
  · simp [Halted,filterProgram,hExit]
  · intro a ha
    apply hFinal.outside a
    intro hOut
    have hk:=retained_length_le value Y t N
    have hOutN : a∈Set.Ico O (O+2*N) := by simp only [Set.mem_Ico] at *; omega
    exact Set.disjoint_left.mp hSep ha hOutN
  · exact (execute_keeps_index filterProgram 0 _ s u filterProgram_keeps_count hTotal).trans hN
  · exact (hNat 15 (by omega)).trans hB
  · exact (hNat 16 (by omega)).trans hO

def inputValue (s : MachineState) (i : ℕ) : ℂ :=
  ⟨s.memory (s.indices 15+2*i),s.memory (s.indices 15+2*i+1)⟩

def outputValues (s : MachineState) : List ℂ :=
  ((List.range (s.indices 0)).map (inputValue s)).filter
    (fun z=>decide (Complex.normSq (z-(⟨s.registers 8,s.registers 9⟩:ℂ))≤s.registers 10*s.registers 10))

theorem filterProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    ∃ q : ℕ, ∃ u : MachineState, execute filterProgram q s=some u ∧ Halted filterProgram u ∧
      q≤17*s.indices 0+8 ∧ u.indices 1=(outputValues s).length ∧
      Words u.memory (s.indices 16) (outputValues s) ∧
      (∀ a, a∉Set.Ico (s.indices 16) (s.indices 16+2*(outputValues s).length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0), u.memory a=s.memory a) ∧
      u.indices 0=s.indices 0 ∧ (∀ r, 8≤r → u.indices r=s.indices r) ∧
      (∀ r, 8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,u,hRun,hHalt,hCost,hCount,hWords,hOutside,hInput,hN,hB,hO,hNat,hReal⟩ :=
    filterProgram_executes (s.indices 0) (s.indices 15) (s.indices 16) (inputValue s)
      ⟨s.registers 8,s.registers 9⟩ (s.registers 10) s hpc rfl rfl rfl rfl rfl rfl hSep
      (by intro i _; exact ⟨rfl,rfl⟩)
  have he : retained (inputValue s) ⟨s.registers 8,s.registers 9⟩ (s.registers 10) (s.indices 0)=outputValues s :=
    retained_eq_filter _ _ _ _
  rw [he] at hCount hWords hOutside
  exact ⟨q,u,hRun,hHalt,hCost,hCount,hWords,hOutside,hInput,hN,hNat,hReal⟩

theorem filterProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    ∃ q : ℕ, ∃ u : MachineState, execute (embedProgram before filterProgram after stop) q s=some u ∧
      (embedProgram before filterProgram after stop)[u.pc]?=some stop ∧
      q≤17*s.indices 0+8 ∧ u.indices 1=(outputValues s).length ∧
      Words u.memory (s.indices 16) (outputValues s) ∧
      (∀ a, a∉Set.Ico (s.indices 16) (s.indices 16+2*(outputValues s).length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0), u.memory a=s.memory a) ∧
      u.indices 0=s.indices 0 ∧ (∀ r, 8≤r → u.indices r=s.indices r) ∧
      (∀ r, 8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,u,hRun,hHalt,hCost,hCount,hWords,hOutside,hInput,hN,hNat,hReal⟩ :=
    filterProgram_correct {s with pc:=0} rfl hSep
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hExec:=embedProgram_execute before filterProgram after stop q {s with pc:=0} u hRun
  rw [hStart] at hExec
  exact ⟨q,relocateState before.length u,hExec,embedProgram_halt_target before filterProgram after stop u hHalt,
    hCost,hCount,hWords,hOutside,hInput,hN,hNat,hReal⟩

end NLAComplexDiskFilterExecution
end
