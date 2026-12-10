module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantPivotProgressDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantSearchLoopDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantSetupDraftWork

@[expose] public section

/-! Finite outer pivot induction, including genuine singular search failure and normal
triangular return. No pivot/trace/determinant oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

structure DeterminantResult (k source arena : ℕ) (initial final : MachineState) : Prop where
  halted : Halted determinantProgram final
  value : (⟨final.registers 8,final.registers 9⟩:ℂ)=(sourceMatrix k source initial.memory).det
  order : final.indices 0=k
  output : final.indices 16=arena
  frontier : final.indices 17=arena+2*k*k
  memory : ∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=initial.memory address
  indices : ∀ r,42700≤r → final.indices r=initial.indices r
  reals : ∀ r,32≤r → final.registers r=initial.registers r

theorem completed_leadingProduct (k arena : ℕ) (memory : ℕ→ℝ)
    (hUpper : PartialUpper k (sourceMatrix k arena memory)) :
    leadingProduct k arena k memory=(sourceMatrix k arena memory).det := by
  rw [completed_det _ hUpper]
  exact (Fin.prod_univ_eq_prod_range (fun i=>readComplex memory arena (i*k+i)) k).symm

def searchStarted (s : MachineState) : MachineState :=
  { s with
    pc:=25
    indices:=Function.update s.indices 42621 (s.indices 42620+s.indices 42600) }

theorem cached_searchStarted {k source arena : ℕ} {s : MachineState}
    (h : Cached k source arena s) : Cached k source arena (searchStarted s) := by
  rcases h with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨by simpa [searchStarted] using h0,by simpa [searchStarted] using h1,
    by simpa [searchStarted] using h2,by simpa [searchStarted] using hk,
    by simpa [searchStarted] using hs,by simpa [searchStarted] using ha,
    by simpa [searchStarted] using hn,by simpa [searchStarted] using hw,hz⟩

theorem outer_pivot_loop (k source arena j : ℕ) (epsilon : ℂ) (initial current : MachineState)
    (h : PivotInvariant k source arena j epsilon initial current) :
    ∃ ticks final,execute determinantProgram ticks current=some final ∧
      ticks≤pivotClock k*(k-j)+6 ∧ DeterminantResult k source arena initial final := by
  have loop : ∀ remaining j,k=j+remaining → ∀ (epsilon : ℂ) (state : MachineState),
      PivotInvariant k source arena j epsilon initial state →
      ∃ ticks final,execute determinantProgram ticks state=some final ∧
        ticks≤pivotClock k*remaining+6 ∧ DeterminantResult k source arena initial final := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hk epsilon state hs
      have hj : j=k := by omega
      let returning : MachineState:={state with pc:=131}
      let final:=regularReturn returning
      have hGuard : execute determinantProgram 1 state=some returning := by
        simp [execute,step,determinantProgram,hs.pc,hs.counter,hs.cached.order,hj,returning]
      have hRun : execute determinantProgram 6 state=some final := by
        rw [show 6=1+5 from rfl,execute_add,hGuard,Option.bind_some]
        exact regularReturn_execute returning rfl
      refine ⟨6,final,hRun,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rfl
      · have hLeading:=completed_leadingProduct k arena state.memory (by simpa only [hj] using hs.triangular)
        change (⟨state.registers 2,state.registers 3⟩:ℂ)=(sourceMatrix k source initial.memory).det
        rw [hs.accumulator,hj,hLeading]
        exact hs.determinant.symm
      · simp [final,regularReturn,returning,hs.cached.order,hs.cached.zero]
      · simp [final,regularReturn,returning,hs.cached.arena,hs.cached.zero]
      · simp [final,regularReturn,returning,hs.cached.arena,hs.cached.words]
      · exact hs.memory
      · intro r hr
        exact ((determinant_high_frames state final 6 hRun).1 r hr).trans (hs.indices r hr)
      · intro r hr
        exact ((determinant_high_frames state final 6 hRun).2 r hr).trans (hs.registers r hr)
    | succ remaining ih =>
      intro j hk epsilon state hs
      have hj : j<k := by omega
      have hBegin : execute determinantProgram 2 state=some (searchStarted state) := by
        simp [execute,step,determinantProgram,hs.pc,hs.counter,hs.cached.order,hj,searchStarted]
      have hd : SearchData k source arena j j state.memory (state.registers 2) (state.registers 3)
          (searchStarted state) := by
        refine ⟨cached_searchStarted hs.cached,?_,?_,rfl,?_,rfl,rfl⟩
        · simpa [searchStarted] using hs.counter
        · simp [searchStarted,hs.counter,hs.cached.zero]
        · intro row h1 h2;omega
      obtain ⟨ts,searched,p,hSearchClock,hSearch,hLow,hHigh,hData,hCase⟩:=
        search_loop k source arena j state.memory (state.registers 2) (state.registers 3)
          (searchStarted state) rfl (by omega) hd
      have hPrefix : execute determinantProgram (2+ts) state=some searched := by
        rw [execute_add,hBegin,Option.bind_some]
        exact hSearch
      rcases hCase with ⟨hFoundPc,hPk,hFound⟩|⟨hFailPc,hPk⟩
      · let jf : Fin k:=⟨j,hj⟩
        let pf : Fin k:=⟨p,hPk⟩
        obtain ⟨td,next,sigma,hStage,hStageClock,hNextPc,hNextCache,hNextCounter,hSign,hDet,hAcc,
          hUpper,hPivot,hPrevious,hMemory⟩:=found_pivot_stage k source arena jf pf searched
            hFoundPc hData.cached hData.pivot hData.row hLow
            (by simpa only [hData.words] using hs.triangular)
            (by simpa only [hData.words,sourceMatrix] using hFound)
        have hRun : execute determinantProgram (2+ts+td) state=some next := by
          rw [execute_add,hPrefix,Option.bind_some]
          exact hStage
        have hNext : PivotInvariant k source arena (j+1) (epsilon*sigma) initial next := by
          apply pivot_invariant_after_stage k source arena jf epsilon sigma initial state next (2+ts+td)
            hs hRun hNextPc hNextCache hNextCounter hSign
          · simpa only [hData.words] using hDet
          · simpa only [hData.accumulatorReal,hData.accumulatorImag] using hAcc
          · exact hUpper
          · exact hPivot
          · simpa only [hData.words] using hPrevious
          · simpa only [hData.words] using hMemory
        obtain ⟨tt,final,hTail,hTailClock,hFinal⟩:=ih (j+1) (by omega) (epsilon*sigma) next hNext
        have hCost : 2+ts+td≤pivotClock k := by
          have hSub : k-j≤k := Nat.sub_le _ _
          unfold pivotClock
          nlinarith
        refine ⟨(2+ts+td)+tt,final,?_,?_,hFinal⟩
        · rw [execute_add,hRun,Option.bind_some]
          exact hTail
        · nlinarith
      · let final:=zeroResult searched
        have hRun : execute determinantProgram (2+ts+7) state=some final := by
          rw [execute_add,hPrefix,Option.bind_some]
          exact (singularReturn_execute searched hFailPc).1
        have hZero : (sourceMatrix k arena state.memory).det=0 := by
          apply singular_column_det_zero _ j hj hs.triangular
          intro row hr
          simpa only [sourceMatrix] using hData.exhausted row.val hr (by omega)
        have hOriginalZero : (sourceMatrix k source initial.memory).det=0 := by
          rw [hs.determinant,hZero,mul_zero]
        have hCost : 2+ts+7≤pivotClock k := by
          have hSub : k-j≤k := Nat.sub_le _ _
          unfold pivotClock
          nlinarith
        refine ⟨2+ts+7,final,hRun,?_,(singularReturn_execute searched hFailPc).2,?_,?_,?_,?_,?_,?_,?_⟩
        · nlinarith [Nat.zero_le (pivotClock k*remaining)]
        · rw [singularReturn_value,hOriginalZero]
        · simp [final,zeroResult,hData.cached.order,hData.cached.zero]
        · simp [final,zeroResult,hData.cached.arena,hData.cached.zero]
        · simp [final,zeroResult,hData.cached.arena,hData.cached.words]
        · intro address ha
          change searched.memory address=initial.memory address
          rw [hData.words]
          exact hs.memory address ha
        · intro r hr
          exact ((determinant_high_frames state final _ hRun).1 r hr).trans (hs.indices r hr)
        · intro r hr
          exact ((determinant_high_frames state final _ hRun).2 r hr).trans (hs.registers r hr)
  exact loop (k-j) j (by have hb:=h.bound;omega) epsilon current h

end NLAExactPivotDeterminantDraft
