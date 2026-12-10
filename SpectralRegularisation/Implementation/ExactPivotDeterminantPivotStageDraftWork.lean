module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantSwapStageDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantPivotLoadDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowsLoopDraftWork

@[expose] public section

/-! A complete found-pivot stage in the same fixed code. The nonzero found word is an
internal result of the separately executed search. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def nextPivot (s : MachineState) : MachineState :=
  { s with
    pc:=23
    indices:=Function.update s.indices 42620 (s.indices 42620+s.indices 42601) }

theorem nextPivot_execute (s : MachineState) (hp : s.pc=127) :
    execute determinantProgram 2 s=some (nextPivot s) := by
  simp [execute,step,determinantProgram,hp,nextPivot]

theorem cached_nextPivot {k source arena : ℕ} {s : MachineState}
    (h : Cached k source arena s) : Cached k source arena (nextPivot s) := by
  rcases h with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨by simpa [nextPivot] using h0,by simpa [nextPivot] using h1,
    by simpa [nextPivot] using h2,by simpa [nextPivot] using hk,
    by simpa [nextPivot] using hs,by simpa [nextPivot] using ha,
    by simpa [nextPivot] using hn,by simpa [nextPivot] using hw,hz⟩

theorem found_pivot_stage (k source arena : ℕ) (j p : Fin k) (s : MachineState)
    (hp : s.pc=37) (hc : Cached k source arena s)
    (hj : s.indices 42620=j.val) (hP : s.indices 42621=p.val) (hjp : j.val ≤ p.val)
    (hUpper : PartialUpper j.val (sourceMatrix k arena s.memory))
    (hFound : sourceMatrix k arena s.memory p j ≠ 0) :
    ∃ (ticks : ℕ) (final : MachineState) (epsilon : ℂ),
      execute determinantProgram ticks s=some final ∧ ticks≤27*k*k+41*k+27 ∧
      final.pc=23 ∧ Cached k source arena final ∧ final.indices 42620=j.val+1 ∧
      (epsilon=1 ∨ epsilon=-1) ∧
      (sourceMatrix k arena s.memory).det=epsilon*(sourceMatrix k arena final.memory).det ∧
      (⟨final.registers 2,final.registers 3⟩:ℂ)=
        epsilon*(⟨s.registers 2,s.registers 3⟩:ℂ)*sourceMatrix k arena final.memory j j ∧
      PartialUpper (j.val+1) (sourceMatrix k arena final.memory) ∧
      sourceMatrix k arena final.memory j j ≠ 0 ∧
      (∀ row : Fin k,row.val < j.val → sourceMatrix k arena final.memory row=sourceMatrix k arena s.memory row) ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) := by
  obtain ⟨ts,swapped,epsilon,hSwap,hSwapClock,hSwapPc,hSwapCache,hSwapJ,hSign,hDet,hAcc,
    hSwapUpper,hPivot,hPrevious,hSwapOutside⟩:=pivot_permutation k source arena j p s hp hc hj hP hjp hUpper hFound
  let ready:=pivotReady swapped
  have hReadyCache:=cached_pivotReady k source arena swapped hSwapCache
  have hReadyJ : ready.indices 42620=j.val :=
    (pivotReady_keeps_indices swapped 42620 (by omega)).trans hSwapJ
  have hReadyRow : ready.indices 42622=j.val+1 := by
    simp only [ready,pivotReady_row,hSwapJ,hSwapCache.one]
  have hWord : (⟨ready.registers 4,ready.registers 5⟩:ℂ)=sourceMatrix k arena ready.memory j j := by
    have hw:=pivotReady_words swapped hSwapCache.one hSwapCache.two
    simpa only [ready,pivotReady_memory,hSwapCache.arena,hSwapCache.order,hSwapJ,sourceMatrix] using hw
  have hReadyMemory : ready.memory=swapped.memory := rfl
  obtain ⟨eliminated,hRows,hRowsPc,hRowsClock,hRowsCache,hRowsJ,hRowsCounter,hRowsUpper,hRowsDet,
    hRowsPrevious,hLow,hNorm,hRowsOutside⟩:=eliminate_all_lower_rows k source arena j ready rfl
      hReadyCache hReadyJ hReadyRow (by simpa only [hReadyMemory] using hSwapUpper)
      (by simpa only [hReadyMemory] using hPivot) hWord (pivotReady_norm swapped)
  let final:=nextPivot eliminated
  let tr:=rowTicks k j.val*(k-(j.val+1))+1
  have hRun : execute determinantProgram (ts+(19+(tr+2))) s=some final := by
    rw [execute_add,hSwap,Option.bind_some,execute_add,pivotReady_execute swapped hSwapPc,
      Option.bind_some,execute_add,hRows,Option.bind_some]
    exact nextPivot_execute eliminated hRowsPc
  have hMem : final.memory=eliminated.memory := rfl
  have hDiag : sourceMatrix k arena final.memory j j=sourceMatrix k arena swapped.memory j j :=
    congrFun (hRowsPrevious j le_rfl) j
  refine ⟨ts+(19+(tr+2)),final,epsilon,hRun,?_,rfl,cached_nextPivot hRowsCache,?_,hSign,?_,?_,hRowsUpper,?_,?_,?_⟩
  · dsimp [tr]
    nlinarith [hRowsClock]
  · simp [final,nextPivot,hRowsJ,hRowsCache.one]
  · simpa only [hMem,hRowsDet,hReadyMemory] using hDet
  · have h2:=hLow 2 (by omega)
    have h3:=hLow 3 (by omega)
    have hMultiply:=pivotReady_accumulator swapped
    rw [show (⟨(pivotReady swapped).registers 4,(pivotReady swapped).registers 5⟩:ℂ)=
      sourceMatrix k arena swapped.memory j j from hWord,hAcc] at hMultiply
    change (⟨eliminated.registers 2,eliminated.registers 3⟩:ℂ)=
      epsilon*(⟨s.registers 2,s.registers 3⟩:ℂ)*sourceMatrix k arena eliminated.memory j j
    rw [h2,h3]
    have hDiagEliminated : sourceMatrix k arena eliminated.memory j j=
        sourceMatrix k arena swapped.memory j j := congrFun (hRowsPrevious j le_rfl) j
    rw [hDiagEliminated]
    exact hMultiply
  · rw [hDiag];exact hPivot
  · intro row hr
    exact (hRowsPrevious row (by omega)).trans (hPrevious row hr)
  · intro address ha
    exact (hRowsOutside address ha).trans (hSwapOutside address ha)

end NLAExactPivotDeterminantDraft
