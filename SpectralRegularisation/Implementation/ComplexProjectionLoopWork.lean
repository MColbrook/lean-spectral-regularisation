module

public import SpectralRegularisation.Implementation.ComplexProjectionDataWork

@[expose] public section

/-! Actual counted coordinate-projection loop. The source reads and the
next stored-word invariant are derived from ordinary input words and span
separation. The existing counted-loop theorem charges every guard and bump.
No trace or clock is an input to this result. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexProjectionLoop
open DeterministicSpectralRegularisation NLAComplexProjectionMachine
  NLAComplexProjectionMemory NLAComplexProjectionData

theorem data_with_pc (initial s : MachineState) (source realBase imagBase : ℕ)
    (xs : List ℂ) (j pc : ℕ) (h : ProjectionData initial source realBase imagBase xs j s) :
    ProjectionData initial source realBase imagBase xs j {s with pc:=pc} := by
  exact ⟨h.sourcePointer,h.realPointer,h.imagPointer,h.memory_eq,h.indicesFrame,h.registersFrame⟩

theorem project_suffix_execute (initial s : MachineState) (source realBase imagBase : ℕ)
    (xs : List ℂ) (j remaining : ℕ) (hCount : j+remaining=xs.length)
    (hpc : s.pc=5) (hCounter : s.indices 1=j)
    (hN : s.indices 0=xs.length) (hOne : s.indices 5=1)
    (hData : ProjectionData initial source realBase imagBase xs j s)
    (hRead : ReadsComplex initial.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase) :
    ∃ ticks final, execute projectProgram ticks s=some final ∧ final.pc=15 ∧
      final.indices 1=xs.length ∧ final.indices 0=xs.length ∧ final.indices 5=1 ∧
      ProjectionData initial source realBase imagBase xs xs.length final ∧
      ticks ≤ 10*remaining+1 := by
  have hBody : ∀ (k : ℕ) (state : MachineState), k < xs.length → state.pc=5 →
      state.indices 1=k → state.indices 0=xs.length → state.indices 5=1 →
      ProjectionData initial source realBase imagBase xs k state →
      ∃ (t : ℕ) (next : MachineState),
        execute projectProgram t {state with pc:=6}=some next ∧ t ≤ 8 ∧
        projectProgram[next.pc]?=some (.indexAdd 1 1 5 5) ∧
        next.indices 1=k ∧ next.indices 0=xs.length ∧ next.indices 5=1 ∧
        ProjectionData initial source realBase imagBase xs (k+1) (countedLoopBump next 1 5 5) := by
    intro k state hk _ hK hLength hUnit hD
    let body : MachineState:={state with pc:=6}
    have hDB : ProjectionData initial source realBase imagBase xs k body :=
      data_with_pc initial state source realBase imagBase xs k 6 hD
    obtain ⟨hRe,hIm,hSeparate⟩:=row_safe_input initial body source realBase imagBase xs k hDB hk hRead hR hI
    have he:=row_execute body (xs.getD k 0) rfl hUnit hRe hIm hSeparate
    have hc:=row_counts body (xs.getD k 0)
    refine ⟨8,rowState body (xs.getD k 0),he,le_rfl,?_,?_,?_,?_,?_⟩
    · rfl
    · exact hc.2.1.trans hK
    · exact hc.1.trans hLength
    · exact hc.2.2.trans hUnit
    · exact row_next initial body source realBase imagBase xs k hDB
  obtain ⟨ticks,final,he,hpcF,hCounterF,hNF,hOneF,hDF,ht⟩:=
    countedLoop_execution_at projectProgram 1 0 5 5 6 15 xs.length 8
      (by decide) (by decide) rfl
      (ProjectionData initial source realBase imagBase xs) hBody remaining j s
      hCount hpc hCounter hN hOne hData
  have hFinal : ProjectionData initial source realBase imagBase xs xs.length final :=
    ⟨hDF.sourcePointer,hDF.realPointer,hDF.imagPointer,hDF.memory_eq,hDF.indicesFrame,hDF.registersFrame⟩
  exact ⟨ticks,final,he,hpcF,hCounterF,hNF,hOneF,hFinal,by omega⟩

theorem projectProgram_execute (source realBase imagBase : ℕ) (xs : List ℂ)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=xs.length)
    (hS : s.indices 15=source) (hRBase : s.indices 16=realBase)
    (hIBase : s.indices 17=imagBase) (hRead : ReadsComplex s.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase) :
    ∃ ticks final, execute projectProgram ticks s=some final ∧ Halted projectProgram final ∧
      final.pc=15 ∧ final.indices 0=xs.length ∧
      ProjectionData s source realBase imagBase xs xs.length final ∧ ticks ≤ 10*xs.length+6 := by
  have heSetup:=setup_execute s hpc
  have hD:=ready_data s source realBase imagBase xs hS hRBase hIBase
  obtain ⟨ticks,final,he,hpcF,hCounterF,hNF,hOneF,hDF,ht⟩:=
    project_suffix_execute s (readyState s) source realBase imagBase xs 0 xs.length
      (by omega) rfl (by simp [readyState]) (by simp [readyState,hN])
      (by simp [readyState]) hD hRead hR hI
  refine ⟨5+ticks,final,?_,project_halted final hpcF,hpcF,hNF,hDF,by omega⟩
  rw [execute_add,heSetup,Option.bind_some]
  exact he

end NLAComplexProjectionLoop
end
