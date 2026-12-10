module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellRuntimeWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCellFramesWork

@[expose] public section

/-! Stored natural labels are compared as exact real casts. The physical
cell operation realizes the existing insertBest function, including a
repeated label and every equality of scores, in at most25 actual ticks. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCellCorrect
open DeterministicSpectralRegularisation NLAFastL1TopTwo NLAFastL1TopTwoCellMachine
  NLAFastL1TopTwoCellRuntime NLAFastL1TopTwoCellFrames NLAFastL1TopTwoCellData

theorem output_data (s : MachineState) (base : ℕ) (f : ℕ → ℝ) (j : ℕ)
    (first second : Option ℕ) (hB : s.indices 114410=base)
    (hV : s.registers 6=f j) (hL : s.registers 7=(j:ℝ))
    (hData : Cell s.memory base f first second) :
    Cell (bodyOutput (readyState s)).memory base f
      (insertBest f j first second).1 (insertBest f j first second).2 := by
  have hInput : (readyState s).registers 6=f j:=by simpa [readyState] using hV
  have hLabel : (readyState s).registers 7=(j:ℝ):=by simpa [readyState] using hL
  cases first with
  | none =>
    have hF : s.memory (base+3)=0:=hData.1
    have h0 : ¬(readyState s).registers 8<(readyState s).registers 0:=by
      simp [readyState,hB,hF]
    have hm : (bodyOutput (readyState s)).memory=
        putEmpty s.memory base (f j) (j:ℝ):=by
      rw [bodyOutput,if_neg h0]
      simpa only [emptyState,hB,hV,hL] using empty_memory s 16
    rw [hm]
    exact empty_correct s.memory base f j
  | some i =>
    have hF : s.memory (base+3)=1 ∧ s.memory (base+4)=f i ∧ s.memory (base+5)=(i:ℝ):=by
      simpa only [Entry,Nat.add_assoc] using hData.1
    have h0 : (readyState s).registers 8<(readyState s).registers 0:=by
      simp [readyState,hB,hF.1]
    have hFirstValue : (readyState s).registers 1=f i:=by simpa [readyState,hB] using hF.2.1
    have hFirstLabel : (readyState s).registers 2=(i:ℝ):=by simpa [readyState,hB] using hF.2.2
    by_cases hLess : f j<f i
    · have h1 : (readyState s).registers 6<(readyState s).registers 1:=by
        simpa only [hInput,hFirstValue] using hLess
      have hm : (bodyOutput (readyState s)).memory=
          putPromote s.memory base (f j) (j:ℝ):=by
        rw [bodyOutput,if_pos h0,if_pos h1]
        simpa only [promoteState,hB,hV,hL] using promote_memory s 16
      rw [hm]
      simpa only [insertBest,if_pos hLess] using promote_correct s.memory base f i j second hData
    · have h1 : ¬(readyState s).registers 6<(readyState s).registers 1:=by
        simpa only [hInput,hFirstValue] using hLess
      by_cases hSame : j=i
      · have h2 : (readyState s).registers 7=(readyState s).registers 2:=by
          rw [hLabel,hFirstLabel,hSame]
        have hm : (bodyOutput (readyState s)).memory=s.memory:=by
          rw [bodyOutput,if_pos h0,if_neg h1,if_pos h2]
          rfl
        rw [hm]
        simpa only [insertBest,if_neg hLess,if_pos hSame] using hData
      · have h2 : (readyState s).registers 7≠(readyState s).registers 2:=by
          rw [hLabel,hFirstLabel]
          exact_mod_cast hSame
        cases second with
        | none =>
          have hS : s.memory (base+6)=0:=hData.2
          have h3 : ¬(readyState s).registers 8<(readyState s).registers 3:=by
            simp [readyState,hB,hS]
          have hm : (bodyOutput (readyState s)).memory=
              putSecond s.memory base (f j) (j:ℝ):=by
            rw [bodyOutput,if_pos h0,if_neg h1,if_neg h2,if_neg h3]
            simpa only [secondState,hB,hV,hL] using second_memory s 16
          rw [hm]
          simpa only [insertBest,if_neg hLess,if_neg hSame,insertMin] using
            second_correct s.memory base f j (some i) none hData
        | some k =>
          have hS : s.memory (base+6)=1 ∧ s.memory (base+7)=f k ∧ s.memory (base+8)=(k:ℝ):=by
            simpa only [Entry,Nat.add_assoc] using hData.2
          have h3 : (readyState s).registers 8<(readyState s).registers 3:=by
            simp [readyState,hB,hS.1]
          have hSecondValue : (readyState s).registers 4=f k:=by
            simpa [readyState,hB] using hS.2.1
          by_cases hReplace : f j<f k
          · have h4 : (readyState s).registers 6<(readyState s).registers 4:=by
              simpa only [hInput,hSecondValue] using hReplace
            have hm : (bodyOutput (readyState s)).memory=
                putSecond s.memory base (f j) (j:ℝ):=by
              rw [bodyOutput,if_pos h0,if_neg h1,if_neg h2,if_pos h3,if_pos h4]
              simpa only [secondState,hB,hV,hL] using second_memory s 16
            rw [hm]
            simpa only [insertBest,if_neg hLess,if_neg hSame,insertMin,if_pos hReplace] using
              second_correct s.memory base f j (some i) (some k) hData
          · have h4 : ¬(readyState s).registers 6<(readyState s).registers 4:=by
              simpa only [hInput,hSecondValue] using hReplace
            have hm : (bodyOutput (readyState s)).memory=s.memory:=by
              rw [bodyOutput,if_pos h0,if_neg h1,if_neg h2,if_pos h3,if_neg h4]
              rfl
            rw [hm]
            simpa only [insertBest,if_neg hLess,if_neg hSame,insertMin,if_neg hReplace] using hData

theorem output_outside (s : MachineState) (base a : ℕ) (hB : s.indices 114410=base)
    (ha : a<base+3 ∨ base+9 ≤ a) : (bodyOutput (readyState s)).memory a=s.memory a := by
  unfold bodyOutput
  split_ifs
  all_goals first
    | (rw [show (promoteState (readyState s)).memory=_ from promote_memory s 16,hB]
       exact promote_outside _ _ _ _ a ha)
    | (rw [show (secondState (readyState s)).memory=_ from second_memory s 16,hB]
       exact second_outside _ _ _ _ a ha)
    | (rw [show (emptyState (readyState s)).memory=_ from empty_memory s 16,hB]
       exact empty_outside _ _ _ _ a ha)
    | rfl

theorem updateProgram_correct (s : MachineState) (hp : s.pc=0) (base : ℕ)
    (f : ℕ → ℝ) (j : ℕ) (first second : Option ℕ) (hB : s.indices 114410=base)
    (hV : s.registers 6=f j) (hL : s.registers 7=(j:ℝ))
    (hData : Cell s.memory base f first second) :
    ∃ ticks final,execute updateProgram ticks s=some final ∧ Halted updateProgram final ∧
      Cell final.memory base f (insertBest f j first second).1 (insertBest f j first second).2 ∧
      (∀ a,a<base+3 ∨ base+9 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114411 ∨ 114419 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 25 := by
  obtain ⟨t,he,hh,ht⟩:=update_execute s hp
  refine ⟨t,bodyOutput (readyState s),he,hh,output_data s base f j first second hB hV hL hData,
    fun a ha=>output_outside s base a hB ha,?_,?_,ht⟩
  · intro i hi
    rw [(body_frames (readyState s)).2.1]
    exact ready_index_frame s i hi
  · intro i hi
    rw [(body_frames (readyState s)).2.2]
    exact ready_real_frame s i hi

end NLAFastL1TopTwoCellCorrect
end
