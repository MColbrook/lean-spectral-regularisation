module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantColumnLoopDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowFactorDraftWork

@[expose] public section

/-! Complete actual elimination of one lower row. The pivot-word and triangular hypotheses
are local posts of earlier executed pivot stages, not additional ordinary-input promises for
the final determinant root. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def nextRow (s : MachineState) : MachineState :=
  { s with
    pc := 81
    indices := Function.update s.indices 42622 (s.indices 42622+s.indices 42601) }

theorem nextRow_execute (s : MachineState) (hp : s.pc=125) :
    execute determinantProgram 2 s=some (nextRow s) := by
  simp [execute,step,determinantProgram,hp,nextRow]

theorem cached_nextRow (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (nextRow s) := by
  constructor
  · simpa [nextRow] using h.zero
  · simpa [nextRow] using h.one
  · simpa [nextRow] using h.two
  · simpa [nextRow] using h.order
  · simpa [nextRow] using h.source
  · simpa [nextRow] using h.arena
  · simpa [nextRow] using h.entries
  · simpa [nextRow] using h.words
  · simpa [nextRow] using h.realZero

theorem eliminate_row (k source arena : ℕ) (i j : Fin k) (s : MachineState)
    (hp : s.pc=81) (hc : Cached k source arena s) (hi : s.indices 42622=i.val)
    (hj : s.indices 42620=j.val) (hji : j.val < i.val)
    (hUpper : PartialUpper j.val (sourceMatrix k arena s.memory))
    (hPivot : sourceMatrix k arena s.memory j j ≠ 0)
    (hPivotWords : (⟨s.registers 4,s.registers 5⟩:ℂ)=sourceMatrix k arena s.memory j j)
    (hNorm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5) :
    ∃ final,execute determinantProgram (27*(k-j.val)+20) s=some final ∧ final.pc=81 ∧
      Cached k source arena final ∧ final.indices 42622=i.val+1 ∧ final.indices 42620=j.val ∧
      sourceMatrix k arena final.memory=subtractRow (sourceMatrix k arena s.memory) i j
        (sourceMatrix k arena s.memory i j/sourceMatrix k arena s.memory j j) ∧
      (sourceMatrix k arena final.memory).det=(sourceMatrix k arena s.memory).det ∧
      PartialUpper j.val (sourceMatrix k arena final.memory) ∧
      sourceMatrix k arena final.memory i j=0 ∧
      (∀ row : Fin k,row.val ≤ j.val → sourceMatrix k arena final.memory row=sourceMatrix k arena s.memory row) ∧
      (∀ r,r < 6 → final.registers r=s.registers r) ∧ final.registers 10=s.registers 10 ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) := by
  have hWordNonzero : (⟨s.registers 4,s.registers 5⟩:ℂ) ≠ 0 := by rw [hPivotWords];exact hPivot
  have hDen : s.registers 10 ≠ 0 := by
    rw [hNorm]
    exact pivot_normSq_ne_zero (⟨s.registers 4,s.registers 5⟩:ℂ) hWordNonzero
  let entry : MachineState:={s with pc:=82}
  have hGuard : execute determinantProgram 1 s=some entry := by
    simp [execute,step,determinantProgram,hp,hi,hc.order,i.isLt,entry]
  have hFactorRun : execute determinantProgram 16 entry=some (rowFactorReady entry) :=
    rowFactorReady_execute entry rfl hDen
  have hCacheEntry : Cached k source arena entry := by
    rcases hc with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
    exact ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  have hCacheReady:=cached_rowFactorReady k source arena entry hCacheEntry
  have hReadyI : (rowFactorReady entry).indices 42622=i.val :=
    (rowFactorReady_keeps_indices entry 42622 (by omega)).trans hi
  have hReadyJ : (rowFactorReady entry).indices 42620=j.val :=
    (rowFactorReady_keeps_indices entry 42620 (by omega)).trans hj
  have hReadyColumn : (rowFactorReady entry).indices 42623=j.val := by
    rw [rowFactorReady_column,hj,hc.zero,Nat.add_zero]
  have hReadyMemory : (rowFactorReady entry).memory=s.memory := rfl
  obtain ⟨u,hColumns,hPc,hMatrix,hDet,hCached,hRow,hPivotIndex,hAr,hAi,hOutside,hLow⟩:=
    row_columns_correct k source arena i j (rowFactorReady entry) rfl hCacheReady hReadyI hReadyJ
      hReadyColumn hji (by simpa only [hReadyMemory] using hUpper)
  let final:=nextRow u
  have hAll : execute determinantProgram (27*(k-j.val)+20) s=some final := by
    rw [show 27*(k-j.val)+20=1+(16+((27*(k-j.val)+1)+2)) by omega,
      execute_add,hGuard,Option.bind_some,execute_add,hFactorRun,Option.bind_some,
      execute_add,hColumns,Option.bind_some]
    exact nextRow_execute u hPc
  have hFactor:=rowFactorReady_value entry hc.one hc.two hNorm
  rw [hc.arena,hc.order,hi,hj,hPivotWords] at hFactor
  have hm : sourceMatrix k arena final.memory=subtractRow (sourceMatrix k arena s.memory) i j
      (sourceMatrix k arena s.memory i j/sourceMatrix k arena s.memory j j) := by
    simpa only [final,nextRow,hReadyMemory,hFactor,sourceMatrix] using hMatrix
  refine ⟨final,hAll,rfl,cached_nextRow k source arena u hCached,?_,?_,hm,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [final,nextRow,hRow,hCached.one]
  · simpa [final,nextRow] using hPivotIndex
  · simpa only [final,nextRow,hReadyMemory] using hDet
  · rw [hm]
    exact subtractRow_partialUpper (sourceMatrix k arena s.memory) j i hji _ hUpper
  · rw [hm]
    exact subtractRow_pivot_zero (sourceMatrix k arena s.memory) i j hPivot
  · intro row hr
    rw [hm]
    exact subtractRow_previous_rows (sourceMatrix k arena s.memory) j i row hji hr _
  · intro r hr
    exact (hLow r (by omega)).trans (rowFactorReady_keeps_reals entry r hr)
  · exact (hLow 10 (by omega)).trans (rowFactorReady_norm entry)
  · intro address ha
    exact hOutside address ha

end NLAExactPivotDeterminantDraft
