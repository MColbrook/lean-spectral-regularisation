module

public import SpectralRegularisation.Implementation.DenseSkinnyGridLoopsWork
public import SpectralRegularisation.Implementation.DenseSkinnyFinishWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyRoot
open Matrix DeterministicSpectralRegularisation NLADenseSkinnyProgram NLADenseSkinnySetup
open NLADenseSkinnyInitialization NLADenseSkinnyControl NLADenseSkinnyGridInvariant
open NLADenseSkinnyGridLoops NLADenseSkinnyFinish NLADenseSkinnyCompletion NLAMatrixMemoryRefinement NLAThinProductBlocking

def positiveClock (q R n w : ℕ) : ℕ :=
  blockCount n w*blockCount n w*iterationClock q R w+8*paddedOrder n w*w+
    9*blockCount n w+12*n*w+80

def rootClock (q R n w : ℕ) : ℕ := if w = 0 then 8*n*w+13 else positiveClock q R n w

/-- ONE fixed ordinary-field/index program for all runtime n/w and ordinary
dense n by n and skinny n by w arrays. Every allocation, zero-padding, tile gather, multiplication, scatter,
loop-control and final crop is executed and charged. Input/output aliases are
allowed: the raw output is written only after the complete padded result. -/
theorem denseSkinnyProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out : ℕ) (s : MachineState) (hpc : s.pc = 0) (h : RawInputs n w a b out s) :
    ∃ ticks final, execute (denseSkinnyProgram scheme) ticks s = some final ∧ Halted (denseSkinnyProgram scheme) final ∧
      final.pc = address scheme 11 ∧ ticks ≤ rootClock q R n w ∧
      NLADenseSkinnyTileInputs.readSkinny final.memory out n w = NLADenseSkinnyTileInputs.readDense s.memory a n*NLADenseSkinnyTileInputs.readSkinny s.memory b n w ∧
      RawInputs n w a b out final ∧
      (∀ x, (x < out ∨ out+2*n*w ≤ x) →
        (x < freshBase n w a b out ∨ workspaceEnd q R n w a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have heEntry := entry_execute scheme s hpc
  let entered := entryState scheme s
  have hEnteredRaw : RawInputs n w a b out entered := by
    constructor <;> simp [entered,entryState,h.n_eq,h.w_eq,h.left_eq,h.right_eq,h.output_eq]
  have hEnteredZero : entered.indices 1617 = 0 := by simp [entered,entryState]
  by_cases hwZero : w = 0
  · subst w
    have hPosition : entered.pc = address scheme 1 := by simp [entered,entryState,h.w_eq]
    obtain ⟨tZero,zeroed,hZeroTrace,htZero,hZeroValue,hZeroRaw,hmZero,hiZero,hrZero⟩ :=
      zero_trace scheme n 0 a b out entered hEnteredRaw hEnteredZero
    have heZero := execute_sources scheme 1 tZero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [sources]) entered zeroed hPosition hZeroTrace
    let final : MachineState := {zeroed with pc := address scheme 11}
    refine ⟨2+tZero,final,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · rw [execute_add,heEntry,Option.bind_some]
      exact heZero
    · exact final_halt scheme
    · change 2+tZero ≤ 8*n*0+13
      omega
    · exact Subsingleton.elim _ _
    · exact hZeroRaw.transfer (by intro i hlo hhi;rfl)
    · intro x hx hWork
      exact hmZero x hx
    · intro i hi
      exact (hiZero i hi).trans (by simp [entered,entryState,show i ≠ 1617 by omega])
    · intro i hi
      exact hrZero i hi
  · have hw : 0 < w := by omega
    have hPosition : entered.pc = address scheme 2 := by simp [entered,entryState,h.w_eq,hw]
    obtain ⟨tInit,prepared,hInit,htInit,hCache,hRow,hColumn,hZero,hmInit,hiInit,hrInit⟩ :=
      initialization_trace scheme n w a b out hw entered hEnteredRaw hEnteredZero
    have heInit := execute_sources scheme 2 tInit (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [sources]) entered prepared hPosition hInit
    let ready : MachineState := {prepared with pc := address scheme 3}
    change execute (denseSkinnyProgram scheme) tInit entered = some ready at heInit
    have hReadyCache := cache_with_pc hCache (address scheme 3)
    have hGrid : GridInvariant q R n w a b out 0 0 s ready :=
      initial_grid_invariant q R n w a b out s ready hReadyCache hZero hmInit
    obtain ⟨tLoop,filled,heLoop,hpLoop,htLoop,hCompleted,hFilledRow,hiLoop,hrLoop⟩ :=
      row_loop scheme hq n w a b out 0 (blockCount n w) s ready rfl hGrid hRow (by omega)
    obtain ⟨tCrop,cropped,hCrop,htCrop,hValue,hmCrop,hiCrop,hrCrop⟩ := crop_trace scheme n w a b out filled hCompleted.toCaches
    rw [completed_grid_values q R n w a b out hw s filled hCompleted] at hValue
    have heCrop := execute_sources scheme 10 tCrop (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [sources]) filled cropped hpLoop hCrop
    let final : MachineState := {cropped with pc := address scheme 11}
    have hFinalRaw : RawInputs n w a b out final :=
      hCompleted.toCaches.toRawInputs.transfer (by intro i hlo hhi;exact hiCrop i hlo (by omega))
    refine ⟨2+(tInit+(tLoop+tCrop)),final,?_,?_,rfl,?_,hValue,hFinalRaw,?_,?_,?_⟩
    · rw [execute_add,heEntry,Option.bind_some,execute_add,heInit,Option.bind_some,
        execute_add,heLoop,Option.bind_some]
      exact heCrop
    · exact final_halt scheme
    · change _ ≤ if w = 0 then _ else positiveClock q R n w
      rw [ite_eq_right hwZero]
      dsimp only [positiveClock]
      nlinarith only [htInit,htLoop,htCrop]
    · intro x hx hWork
      exact (hmCrop x hx).trans (hCompleted.memory x hWork)
    · intro i hi
      exact (hiCrop i (by omega) (by omega)).trans ((hiLoop i hi).trans ((hiInit i hi).trans
        (by simp [entered,entryState,show i ≠ 1617 by omega])))
    · intro i hi
      exact (hrCrop i hi).trans ((hrLoop i hi).trans (hrInit i hi))

end NLADenseSkinnyRoot

