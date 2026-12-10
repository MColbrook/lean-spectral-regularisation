module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantSwapLoopDraftWork

@[expose] public section

/-! The actual pivot-row test, optional complete swap, and two real sign negations. Search
bounds/nonzero words come from actual search. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

theorem Cached.pc_transfer {k source arena : ℕ} {s : MachineState}
    (h : Cached k source arena s) (pc : ℕ) : Cached k source arena {s with pc:=pc} := by
  rcases h with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩

def swapInitialized (s : MachineState) : MachineState :=
  {s with pc:=39,indices:=Function.update s.indices 42624 0}

def swapSigned (s : MachineState) : MachineState :=
  { s with
    pc:=62
    registers:=Function.update (Function.update s.registers 2 (-s.registers 2)) 3 (-s.registers 3) }

theorem cached_swapInitialized {k source arena : ℕ} {s : MachineState}
    (h : Cached k source arena s) : Cached k source arena (swapInitialized s) := by
  rcases h with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  simpa [swapInitialized] using
    (show Cached k source arena {s with pc:=39,indices:=Function.update s.indices 42624 0} from
      ⟨by simpa using h0,by simpa using h1,by simpa using h2,by simpa using hk,
        by simpa using hs,by simpa using ha,by simpa using hn,by simpa using hw,hz⟩)

theorem cached_swapSigned {k source arena : ℕ} {s : MachineState}
    (h : Cached k source arena s) : Cached k source arena (swapSigned s) := by
  rcases h with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨h0,h1,h2,hk,hs,ha,hn,hw,by simpa [swapSigned] using hz⟩

theorem swapSigned_execute (s : MachineState) (hp : s.pc=60) (hz : s.registers 0=0) :
    execute determinantProgram 2 s=some (swapSigned s) := by
  simp [execute,step,determinantProgram,hp,hz,swapSigned]

theorem swapSigned_value (s : MachineState) :
    (⟨(swapSigned s).registers 2,(swapSigned s).registers 3⟩:ℂ)=
      -(⟨s.registers 2,s.registers 3⟩:ℂ) := by
  apply Complex.ext <;> simp [swapSigned]

theorem pivot_permutation (k source arena : ℕ) (j p : Fin k) (s : MachineState)
    (hp : s.pc=37) (hc : Cached k source arena s)
    (hj : s.indices 42620=j.val) (hP : s.indices 42621=p.val) (hjp : j.val ≤ p.val)
    (hUpper : PartialUpper j.val (sourceMatrix k arena s.memory))
    (hFound : sourceMatrix k arena s.memory p j ≠ 0) :
    ∃ (ticks : ℕ) (final : MachineState) (epsilon : ℂ),execute determinantProgram ticks s=some final ∧ ticks≤21*k+5 ∧
      final.pc=62 ∧ Cached k source arena final ∧ final.indices 42620=j.val ∧
      (epsilon=1 ∨ epsilon=-1) ∧
      (sourceMatrix k arena s.memory).det=epsilon*(sourceMatrix k arena final.memory).det ∧
      (⟨final.registers 2,final.registers 3⟩:ℂ)=epsilon*(⟨s.registers 2,s.registers 3⟩:ℂ) ∧
      PartialUpper j.val (sourceMatrix k arena final.memory) ∧
      sourceMatrix k arena final.memory j j ≠ 0 ∧
      (∀ row : Fin k,row.val < j.val → sourceMatrix k arena final.memory row=sourceMatrix k arena s.memory row) ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) := by
  by_cases hEqual : j=p
  · have hNo : ¬j.val < p.val := by simp [hEqual]
    let final : MachineState:={s with pc:=62}
    refine ⟨1,final,1,?_,by omega,rfl,hc.pc_transfer 62,hj,Or.inl rfl,?_,?_,hUpper,?_,?_,?_⟩
    · simp [execute,step,determinantProgram,hp,hj,hP,hNo,final]
    · simp [final]
    · simp [final]
    · simpa only [final,hEqual] using hFound
    · intro row _;rfl
    · intro address _;rfl
  · have hLt : j.val < p.val := by
      have hn : j.val ≠ p.val := fun heq=>hEqual (Fin.ext heq)
      omega
    have hStart : execute determinantProgram 2 s=some (swapInitialized s) := by
      simp [execute,step,determinantProgram,hp,hj,hP,hLt,swapInitialized,hc.zero]
    have hInit:=cached_swapInitialized hc
    obtain ⟨swapped,hSwap,hSwapPc,hCache,hPivot,hSearch,hMatrix,hDet,hLow,hOutside⟩:=
      swap_rows_correct k source arena j p (swapInitialized s) rfl hInit
        (by simpa [swapInitialized] using hj) (by simpa [swapInitialized] using hP)
        (by simp [swapInitialized]) hEqual
    let final:=swapSigned swapped
    have hSign:=swapSigned_execute swapped hSwapPc hCache.realZero
    have hRun : execute determinantProgram (2+(21*k+1)+2) s=some final := by
      rw [show 2+(21*k+1)+2=2+((21*k+1)+2) by omega,execute_add,hStart,Option.bind_some,
        execute_add,hSwap,Option.bind_some]
      exact hSign
    have hm : sourceMatrix k arena final.memory=swapRows (sourceMatrix k arena s.memory) j p := hMatrix
    refine ⟨2+(21*k+1)+2,final,-1,hRun,by omega,rfl,cached_swapSigned hCache,hPivot,
      Or.inr rfl,?_,?_,?_,?_,?_,?_⟩
    · rw [hm,swapRows_det _ j p hEqual];simp
    · rw [swapSigned_value,hLow 2 (by omega),hLow 3 (by omega)]
      simp [swapInitialized]
    · rw [hm];exact swapRows_partialUpper _ j p hjp hUpper
    · rw [hm,swapRows_pivot];exact hFound
    · intro row hr
      rw [hm];exact swapRows_previous_rows _ j p row hjp hr
    · exact hOutside

end NLAExactPivotDeterminantDraft
