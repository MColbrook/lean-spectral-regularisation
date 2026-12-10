module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionLoopStateWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionInvariantUpdateWork

@[expose] public section

/-! Actual initialization, unit diagonal stores and column advance for the
ordinary substitution producer. The zero basis is executed, never assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionColumns
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionProgram NLASeedTriangularSubstitutionState
  NLASeedTriangularSubstitutionLoopState NLASeedTriangularSubstitutionInvariant
  NLASeedDescendingVandermondeMemory

theorem zero_start (initial : MachineState) (hp : initial.pc=0) :
    ∃ ticks final,execute substitutionProgram ticks initial=some final ∧
      ticks ≤ 8*(initial.indices 101000*initial.indices 101000)+15 ∧
      OuterInvariant (initial.indices 101000) (initial.indices 101001) (initial.indices 101002)
        (initial.indices 101003) (initial.indices 101004) 0 initial final := by
  let prepared:=callResult 0 1 (run setupAssignments {initial with pc:=0})
  have hSetup:=program_correct setupAssignments {initial with pc:=0} rfl
  have heSetup : execute substitutionProgram 9 initial=some prepared :=
    execute_call 0 1 (program setupAssignments) (by decide) rfl initial
      (run setupAssignments {initial with pc:=0}) (by simpa only [address,blockLengths,List.take_zero,List.sum_nil] using hp)
      8 hSetup.1 hSetup.2.1
  have hP : Parameters (initial.indices 101000) (initial.indices 101001) (initial.indices 101002)
      (initial.indices 101003) (initial.indices 101004) prepared :=
    (setup_parameters {initial with pc:=0}).call_transfer 0 1
  have hValues:=setup_values {initial with pc:=0}
  have h0 : prepared.indices 0=2*(initial.indices 101000*initial.indices 101000) := hValues.1
  have h16 : prepared.indices 16=initial.indices 101003 := hValues.2.1
  have hCol : prepared.indices 101100=0 := hValues.2.2
  have hMemory : prepared.memory=initial.memory := run_memory setupAssignments {initial with pc:=0}
  obtain ⟨ticks,raw,heRaw,hhRaw,hpcRaw,hClock,hZero,hFrame,hCount,hEnd,hIndices,hReals⟩:=
    NLAMemoryZero.zeroProgram_correct (2*(initial.indices 101000*initial.indices 101000))
      (initial.indices 101003) {prepared with pc:=0} rfl h0 h16
  let final:=callResult 1 2 raw
  have heZero : execute substitutionProgram (ticks+1) prepared=some final :=
    execute_call 1 2 NLAMemoryZero.zeroProgram (by decide) rfl prepared raw rfl ticks heRaw hhRaw
  have hNewP : Parameters (initial.indices 101000) (initial.indices 101001) (initial.indices 101002)
      (initial.indices 101003) (initial.indices 101004) final := by
    apply hP.transfer
    intro r hr
    exact hIndices r (by
      simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hWords : ∀ r c : Fin (initial.indices 101000),
      basisWord (initial.indices 101000) (initial.indices 101003) final.memory r c=0 := by
    intro r c
    have ht:=flatten_lt (initial.indices 101000) r.val c.val r.is_lt c.is_lt
    apply Complex.ext
    · exact hZero (2*(r.val*initial.indices 101000+c.val)) (by omega)
    · exact hZero (2*(r.val*initial.indices 101000+c.val)+1) (by omega)
  refine ⟨9+(ticks+1),final,NLAScalarTrialSelector.execute_trans substitutionProgram 9 (ticks+1)
    initial prepared final heSetup heZero,by omega,⟨hNewP,rfl,?_,initial_outer _ _ _ _ _ _ hWords,?_⟩⟩
  · exact (hIndices 101100 (by decide)).trans hCol
  · intro x hx hs
    exact (hFrame x hx).trans (congrFun hMemory x)

theorem column_start (n matrix values basis scratch j : ℕ) (initial s : MachineState)
    (h : OuterInvariant n matrix values basis scratch j initial s) (hj : j < n) :
    ∃ final,execute substitutionProgram 13 s=some final ∧
      InnerInvariant n matrix values basis scratch j j initial final := by
  let guarded : MachineState:={s with pc:=address 3}
  let rawCol:=run columnAssignments {guarded with pc:=0}
  let prepared:=callResult 3 4 rawCol
  let rawDiag:=diagonalState {prepared with pc:=0}
  let final:=callResult 4 5 rawDiag
  have heGuard:=guard_execution 2 101100 101000 (address 3) (address 9) (by decide) rfl s h.pc
  simp only [h.column,h.count,if_pos hj] at heGuard
  have hcRaw:=program_correct columnAssignments {guarded with pc:=0} rfl
  have heColumn : execute substitutionProgram 7 guarded=some prepared :=
    execute_call 3 4 (program columnAssignments) (by decide) rfl guarded rawCol rfl 6 hcRaw.1 hcRaw.2.1
  have hColP : Parameters n matrix values basis scratch prepared :=
    ((column_parameters h.toParameters).pc_transfer 0).call_transfer 3 4
  have hcv:=column_values (h.toParameters.pc_transfer 0)
  have hcRow : prepared.indices 101101=j := hcv.1.trans h.column
  have hc0 : prepared.indices 101011=basis+2*(j*n+j) := by
    change (run columnAssignments {guarded with pc:=0}).indices 101011=_
    simpa only [h.column] using hcv.2.1
  have hc1 : prepared.indices 101012=basis+2*(j*n+j)+1 := by
    change (run columnAssignments {guarded with pc:=0}).indices 101012=_
    simpa only [h.column] using hcv.2.2.1
  have hcCol : prepared.indices 101100=j := hcv.2.2.2.trans h.column
  have hcMemory : prepared.memory=s.memory := run_memory columnAssignments {guarded with pc:=0}
  have hdRaw:=diagonal_execution {prepared with pc:=0} rfl
  have heDiag : execute substitutionProgram 5 prepared=some final :=
    execute_call 4 5 diagonalProgram (by decide) rfl prepared rawDiag rfl 4 hdRaw.1 hdRaw.2
  have hNewP : Parameters n matrix values basis scratch final :=
    ((diagonal_parameters hColP).pc_transfer 4).call_transfer 4 5
  have hMemory : final.memory=putWord s.memory basis (j*n+j) 1 := by
    change (diagonalState {prepared with pc:=0}).memory=_
    rw [diagonal_memory {prepared with pc:=0} basis (j*n+j) hc0 hc1,hcMemory]
  let jj : Fin n:=⟨j,hj⟩
  have hNewWords : Inner n matrix values basis initial.memory final.memory j j := by
    apply h.words.start jj
    intro r c
    rw [hMemory]
    exact put_diagonal_words n basis s.memory jj r c
  have he1:=NLAScalarTrialSelector.execute_trans substitutionProgram 1 7 s guarded prepared heGuard heColumn
  have heAll:=NLAScalarTrialSelector.execute_trans substitutionProgram _ 5 s prepared final he1 heDiag
  refine ⟨final,heAll,⟨hNewP,rfl,hcCol,hcRow,hNewWords,?_⟩⟩
  intro x hx hs
  rw [hMemory,putWord_outside _ _ _ _ _ (by
    have ht:=flatten_lt n j j hj hj;omega) (by have ht:=flatten_lt n j j hj hj;omega)]
  exact h.memory x hx hs

theorem column_advance (n matrix values basis scratch j : ℕ) (initial s : MachineState)
    (h : InnerInvariant n matrix values basis scratch j 0 initial {s with pc:=address 5})
    (hp : s.pc=address 8) :
    ∃ final,execute substitutionProgram 2 s=some final ∧
      OuterInvariant n matrix values basis scratch (j+1) initial final := by
  let final:=callResult 8 2 (run advanceAssignments {s with pc:=0})
  have haRaw:=program_correct advanceAssignments {s with pc:=0} rfl
  have he : execute substitutionProgram 2 s=some final :=
    execute_call 8 2 (program advanceAssignments) (by decide) rfl s
      (run advanceAssignments {s with pc:=0}) hp 1 haRaw.1 haRaw.2.1
  have hNewP : Parameters n matrix values basis scratch final :=
    ((advance_parameters h.toParameters).pc_transfer 0).call_transfer 8 2
  have hNewCol : final.indices 101100=j+1 := by
    have hv:=advance_values (h.toParameters.pc_transfer 0)
    change (run advanceAssignments {s with pc:=0}).indices 101100=_
    change (run advanceAssignments {s with pc:=0}).indices 101100=s.indices 101100+1 at hv
    have hcol : s.indices 101100=j := h.column
    rw [hcol] at hv
    exact hv
  have hm : final.memory=s.memory := run_memory advanceAssignments {s with pc:=0}
  exact ⟨final,he,⟨hNewP,rfl,hNewCol,by simpa only [hm] using h.words.finish,
    fun x hx hs=>(congrFun hm x).trans (h.memory x hx hs)⟩⟩

end NLASeedTriangularSubstitutionColumns
end
