module

/- Fixed-radix all-node evaluation. The compiled node list is fixed independently
of input degree; every variable-length coefficient loop executes on the RAM. -/
public import SpectralRegularisation.Implementation.ToomEvaluatePointWork

@[expose] public section

noncomputable section

namespace NLAToomAllPoints

open DeterministicSpectralRegularisation NLARealRegisterFrames
open NLAToomStridedGather NLAFixedArityToom NLAToomEvaluatePoint

def setupProgram (j : ℕ) : Program := [
  .literal 8 j 1,
  .literal 9 0 2,
  .indexLiteral 25 j 3,
  .indexMul 26 12 25 4,
  .indexLiteral 27 2 5,
  .indexMul 26 26 27 6,
  .indexAdd 19 32 26 7]

def pointCallCode (j start : ℕ) : Program :=
  (setupProgram j).map (relocateInstruction start .halt) ++
    pointProgram.map (relocateInstruction (start + 7) (.indexLiteral 28 0 (start + 61)))

theorem setupProgram_length (j : ℕ) : (setupProgram j).length = 7 := by rfl

theorem pointCallCode_length (j start : ℕ) : (pointCallCode j start).length = 61 := by
  simp [pointCallCode, setupProgram_length, pointProgram_length]

def preparedPoint (j : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 7
    registers := Function.update (Function.update s.registers 8 (j : ℝ)) 9 0
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      25 j) 26 (2 * s.indices 12 * j)) 27 2) 19 (s.indices 32 + 2 * s.indices 12 * j)}

theorem setupProgram_execute (j : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (setupProgram j) 7 s = some (preparedPoint j s) := by
  simp [execute, step, setupProgram, preparedPoint, hpc, mul_comm, mul_left_comm]
  funext r
  by_cases h19 : r = 19 <;> by_cases h25 : r = 25 <;>
    by_cases h26 : r = 26 <;> by_cases h27 : r = 27 <;> simp_all [Function.update_apply]

theorem point_keeps_metadata :
    ∀ r ∈ ([12, 17, 18, 20, 32] : List ℕ), programKeepsIndex pointProgram r := by
  intro r hr
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) <;> unfold programKeepsIndex <;> decide

def callResult (start : ℕ) (s : MachineState) : MachineState :=
  {s with pc := start + 61, indices := Function.update s.indices 28 0}

theorem pointCall_correct (before after : Program) (p : Polynomial ℂ)
    (k d j base temporary destination : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hK : s.indices 0 = k) (hD : s.indices 12 = d)
    (hTemporary : s.indices 17 = temporary) (hSource : s.indices 18 = base)
    (hDestination : s.indices 32 = destination) (hStride : s.indices 20 = d)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d * j + 2 * d ≤ base ∨
      base + 2 * (k * d) ≤ destination + 2 * d * j)
    (hDestTemp : destination + 2 * d * j + 2 * d ≤ temporary ∨
      temporary + 2 * k ≤ destination + 2 * d * j) :
    ∃ steps final,
      execute (before ++ pointCallCode j before.length ++ after) steps s = some final ∧
      final.pc = before.length + 61 ∧
      (∀ i < d, complexWord final.memory (destination + 2 * d * j) i =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff i) ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
        (address < destination + 2 * d * j ∨ destination + 2 * d * j + 2 * d ≤ address) →
        final.memory address = s.memory address) ∧
      final.indices 0 = k ∧ final.indices 12 = d ∧ final.indices 17 = temporary ∧
      final.indices 18 = base ∧ final.indices 20 = d ∧ final.indices 32 = destination ∧
      (∀ r, 29 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ d * (25 * k + 26) + 13 := by
  let full := before ++ pointCallCode j before.length ++ after
  let initial : MachineState := {s with pc := 0}
  let prepared := relocateState before.length (preparedPoint j initial)
  let extendedBefore := before ++ (setupProgram j).map (relocateInstruction before.length .halt)
  let stop : Instruction := .indexLiteral 28 0 (before.length + 61)
  have hInitial : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  have hSetup : execute full 7 s = some prepared := by
    have h := embedProgram_execute before (setupProgram j)
      (pointProgram.map (relocateInstruction (before.length + 7) stop) ++ after) .halt
      7 initial (preparedPoint j initial) (setupProgram_execute j initial rfl)
    rw [hInitial] at h
    simpa only [full, pointCallCode, embedProgram, List.append_assoc, prepared, stop] using h
  have hExtended : extendedBefore.length = before.length + 7 := by
    simp [extendedBefore, setupProgram_length]
  have hFull : embedProgram extendedBefore pointProgram after stop = full := by
    simp [embedProgram, full, pointCallCode, extendedBefore, setupProgram_length, List.append_assoc, stop]
  let pointSource : MachineState := {prepared with pc := 0}
  obtain ⟨t, pointFinal, heSource, hh, hpSource, hw, hm, hf, hn, hi, hr, ht⟩ :=
    pointProgram_correct p k d base temporary
      (destination + 2 * d * j) (j : ℂ) pointSource rfl
      (by simpa [pointSource, prepared, preparedPoint, initial, relocateState] using hK)
      (by simpa [pointSource, prepared, preparedPoint, initial, relocateState] using hD)
      (by simpa [pointSource, prepared, preparedPoint, initial, relocateState] using hTemporary)
      (by simpa [pointSource, prepared, preparedPoint, initial, relocateState] using hSource)
      (by simp [pointSource, prepared, preparedPoint, initial, relocateState, hDestination, hD])
      (by simpa [pointSource, prepared, preparedPoint, initial, relocateState] using hStride)
      (by apply Complex.ext <;> simp [NLAComplexHorner.inputValue, pointSource, prepared, preparedPoint, initial, relocateState])
      hMemory hTempSource hDestSource hDestTemp
  let evaluated := relocateState extendedBefore.length pointFinal
  have hPointStart : relocateState extendedBefore.length pointSource = prepared := by
    have hPreparedPC : prepared.pc = extendedBefore.length := by
      simp [prepared, preparedPoint, hExtended, relocateState]
    cases h : prepared
    simp_all [pointSource, relocateState]
  have he : execute full t prepared = some evaluated := by
    have h := embedProgram_execute extendedBefore pointProgram after stop t pointSource pointFinal heSource
    rw [hFull, hPointStart] at h
    exact h
  have hstop : full[evaluated.pc]? = some stop := by
    rw [← hFull]
    exact embedProgram_halt_target extendedBefore pointProgram after stop pointFinal hh
  have hLast : execute full 1 evaluated = some (callResult before.length evaluated) := by
    simp [execute, step, hstop, stop, callResult]
  have hTrace : execute full (7 + t + 1) s = some (callResult before.length evaluated) := by
    rw [execute_add, execute_add, hSetup, Option.bind_some, he, Option.bind_some]
    exact hLast
  have hMeta (r : ℕ) (hR : r ∈ ([12, 17, 18, 20, 32] : List ℕ)) :
      evaluated.indices r = s.indices r := by
    have h := execute_keeps_index pointProgram r t pointSource pointFinal
      (point_keeps_metadata r hR) heSource
    change pointFinal.indices r = s.indices r
    rw [h]
    have hOptions : r = 12 ∨ r = 17 ∨ r = 18 ∨ r = 20 ∨ r = 32 := by simpa using hR
    have hNot19 : r ≠ 19 := by omega
    have hNot25 : r ≠ 25 := by omega
    have hNot26 : r ≠ 26 := by omega
    have hNot27 : r ≠ 27 := by omega
    simp [pointSource, prepared, preparedPoint, initial, relocateState, Function.update_of_ne hNot19,
      Function.update_of_ne hNot25, Function.update_of_ne hNot26, Function.update_of_ne hNot27]
  refine ⟨7 + t + 1, callResult before.length evaluated, hTrace, rfl, hw, hm, hf, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · simpa [callResult, evaluated, relocateState] using hn
  · simpa [callResult] using (hMeta 12 (by simp)).trans hD
  · simpa [callResult] using (hMeta 17 (by simp)).trans hTemporary
  · simpa [callResult] using (hMeta 18 (by simp)).trans hSource
  · simpa [callResult] using (hMeta 20 (by simp)).trans hStride
  · simpa [callResult] using (hMeta 32 (by simp)).trans hDestination
  · intro r hR
    rw [show (callResult before.length evaluated).indices r = evaluated.indices r by
      simp [callResult, Function.update_of_ne (by omega : r ≠ 28)]]
    change pointFinal.indices r = s.indices r
    rw [hi r (by omega)]
    simp [pointSource, prepared, preparedPoint, initial, relocateState, Function.update_of_ne (by omega : r ≠ 19),
      Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 26),
      Function.update_of_ne (by omega : r ≠ 27)]
  · intro r hR
    change pointFinal.registers r = s.registers r
    rw [hr r (by omega)]
    simp [pointSource, prepared, preparedPoint, initial, relocateState, Function.update_of_ne (by omega : r ≠ 8),
      Function.update_of_ne (by omega : r ≠ 9)]

def allCode : ℕ → ℕ → ℕ → Program
  | 0, _, _ => []
  | remaining + 1, j, start => pointCallCode j start ++ allCode remaining (j + 1) (start + 61)

theorem allCode_length (N j start : ℕ) : (allCode N j start).length = 61 * N := by
  induction N generalizing j start with
  | zero => simp [allCode]
  | succ N ih => simp [allCode, pointCallCode_length, ih]; omega

structure AllInv (p : Polynomial ℂ) (k d base temporary destination : ℕ)
    (original : MachineState) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = k
  dimension : s.indices 12 = d
  temporaryPtr : s.indices 17 = temporary
  source : s.indices 18 = base
  stride : s.indices 20 = d
  destinationPtr : s.indices 32 = destination
  input : ∀ i < k * d, complexWord s.memory base i = p.coeff i
  written : ∀ i < j, ∀ t < d, complexWord s.memory (destination + 2 * d * i) t =
    (blockEvaluation (i : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t
  outside : ∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
    (address < destination ∨ destination + 2 * d * j ≤ address) →
    s.memory address = original.memory address
  indexFrame : ∀ r, 29 ≤ r → s.indices r = original.indices r
  realFrame : ∀ r, 10 ≤ r → s.registers r = original.registers r

theorem allCode_execute (N remaining j : ℕ) (before after : Program)
    (p : Polynomial ℂ) (k d base temporary destination : ℕ) (original s : MachineState)
    (hCount : j + remaining = N) (hpc : s.pc = before.length)
    (hInv : AllInv p k d base temporary destination original j s)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d * N ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d * N ≤ temporary ∨ temporary + 2 * k ≤ destination) :
    ∃ steps final,
      execute (before ++ allCode remaining j before.length ++ after) steps s = some final ∧
      final.pc = before.length + 61 * remaining ∧
      AllInv p k d base temporary destination original N final ∧
      steps ≤ remaining * (d * (25 * k + 26) + 13) := by
  induction remaining generalizing j before s with
  | zero =>
    have hj : j = N := by omega
    subst j
    exact ⟨0, s, rfl, by simpa using hpc, hInv, by omega⟩
  | succ remaining ih =>
    have hj : j < N := by omega
    have hTile : 2 * d * j + 2 * d ≤ 2 * d * N := by
      have h := Nat.mul_le_mul_left (2 * d) (Nat.succ_le_of_lt hj)
      simpa [Nat.mul_add, Nat.mul_one] using h
    let tail := allCode remaining (j + 1) (before.length + 61) ++ after
    obtain ⟨t, middle, he, hp, hw, hm, hf, hn, hd, ht, hb, hs, ho, hi, hr, hcost⟩ :=
      pointCall_correct before tail p k d j base temporary destination s hpc
        hInv.count hInv.dimension hInv.temporaryPtr hInv.source hInv.destinationPtr hInv.stride hInv.input
        hTempSource (by rcases hDestSource with h | h <;> omega)
        (by rcases hDestTemp with h | h <;> omega)
    have hNext : AllInv p k d base temporary destination original (j + 1) middle := by
      refine ⟨hn, hd, ht, hb, hs, ho, hm, ?_, ?_, ?_, ?_⟩
      · intro i hI t hT
        by_cases hOld : i < j
        · have hEarlier : 2 * d * i + 2 * d ≤ 2 * d * j := by
            have h := Nat.mul_le_mul_left (2 * d) (Nat.succ_le_of_lt hOld)
            simpa [Nat.mul_add, Nat.mul_one] using h
          have hIlt : i < N := by omega
          have hBound : 2 * d * i + 2 * d ≤ 2 * d * N := by omega
          have hRe := hf (destination + 2 * d * i + 2 * t)
            (by rcases hDestTemp with h | h <;> omega) (Or.inl (by omega))
          have hIm := hf (destination + 2 * d * i + 2 * t + 1)
            (by rcases hDestTemp with h | h <;> omega) (Or.inl (by omega))
          have hWord : complexWord middle.memory (destination + 2 * d * i) t =
              complexWord s.memory (destination + 2 * d * i) t := by
            apply Complex.ext <;> dsimp [complexWord] <;> assumption
          exact hWord.trans (hInv.written i hOld t hT)
        · have hEq : i = j := by omega
          subst i
          exact hw t hT
      · intro address hT hD
        have hEnd : destination + 2 * d * (j + 1) = destination + 2 * d * j + 2 * d := by ring
        rw [hEnd] at hD
        rw [hf address hT (by omega)]
        exact hInv.outside address hT (by omega)
      · intro r hR
        exact (hi r hR).trans (hInv.indexFrame r hR)
      · intro r hR
        exact (hr r hR).trans (hInv.realFrame r hR)
    let nextBefore := before ++ pointCallCode j before.length
    have hBefore : nextBefore.length = before.length + 61 := by
      simp [nextBefore, pointCallCode_length]
    obtain ⟨tt, final, heTail, hpTail, hFinal, hTailCost⟩ :=
      ih (j + 1) nextBefore middle (by omega) (by simpa [hBefore] using hp) hNext
    have hFull : before ++ allCode (remaining + 1) j before.length ++ after =
        before ++ pointCallCode j before.length ++ tail := by
      simp [allCode, tail, List.append_assoc]
    have hTailProgram : before ++ pointCallCode j before.length ++ tail =
        nextBefore ++ allCode remaining (j + 1) nextBefore.length ++ after := by
      simp [nextBefore, tail, pointCallCode_length, List.append_assoc]
    refine ⟨t + tt, final, ?_, ?_, hFinal, ?_⟩
    · rw [hFull, execute_add, he, Option.bind_some, hTailProgram]
      exact heTail
    · rw [hpTail, hBefore]
      omega
    · calc
        t + tt ≤ (d * (25 * k + 26) + 13) + remaining * (d * (25 * k + 26) + 13) := by omega
        _ = (remaining + 1) * (d * (25 * k + 26) + 13) := by ring

def allPointsProgram (N : ℕ) : Program := allCode N 0 0 ++ [.halt]

theorem allPointsProgram_length (N : ℕ) : (allPointsProgram N).length = 61 * N + 1 := by
  simp [allPointsProgram, allCode_length]

/-- N is fixed by the chosen Toom radix. The compiled code has fixed length
61N+1, while the variable coefficient count d is handled by actual loops. -/
theorem allPointsProgram_correct (N : ℕ) (p : Polynomial ℂ)
    (k d base temporary destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hK : s.indices 0 = k) (hD : s.indices 12 = d)
    (hTemporary : s.indices 17 = temporary) (hSource : s.indices 18 = base)
    (hDestination : s.indices 32 = destination) (hStride : s.indices 20 = d)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d * N ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d * N ≤ temporary ∨ temporary + 2 * k ≤ destination) :
    ∃ steps final, execute (allPointsProgram N) steps s = some final ∧
      Halted (allPointsProgram N) final ∧ final.pc = 61 * N ∧
      (∀ j < N, ∀ t < d, complexWord final.memory (destination + 2 * d * j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t) ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
        (address < destination ∨ destination + 2 * d * N ≤ address) →
        final.memory address = s.memory address) ∧
      final.indices 0 = k ∧ final.indices 12 = d ∧ final.indices 17 = temporary ∧
      final.indices 18 = base ∧ final.indices 20 = d ∧ final.indices 32 = destination ∧
      (∀ r, 29 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ N * (d * (25 * k + 26) + 13) := by
  have hi : AllInv p k d base temporary destination s 0 s := by
    refine ⟨hK, hD, hTemporary, hSource, hStride, hDestination, hMemory, ?_, ?_, ?_, ?_⟩
    · intro j hJ
      omega
    · intro address hT hD
      rfl
    · intro r hR
      rfl
    · intro r hR
      rfl
  obtain ⟨steps, final, he, hp, hFinal, ht⟩ := allCode_execute N N 0 [] [.halt] p k d base temporary
    destination s s (by omega) hpc hi hTempSource hDestSource hDestTemp
  change execute (allPointsProgram N) steps s = some final at he
  have hp' : final.pc = 61 * N := by simpa using hp
  refine ⟨steps, final, he, ?_, hp', hFinal.written, hFinal.input, hFinal.outside,
    hFinal.count, hFinal.dimension, hFinal.temporaryPtr, hFinal.source, hFinal.stride,
    hFinal.destinationPtr, hFinal.indexFrame, hFinal.realFrame, ht⟩
  change (allCode N 0 0 ++ [.halt])[final.pc]? = some .halt
  rw [hp', ← allCode_length N 0 0]
  exact instruction_at_prefix (allCode N 0 0) [] .halt

theorem allPointsProgram_in_caller (before after : Program) (stop : Instruction)
    (N : ℕ) (p : Polynomial ℂ) (k d base temporary destination : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hK : s.indices 0 = k) (hD : s.indices 12 = d)
    (hTemporary : s.indices 17 = temporary) (hSource : s.indices 18 = base)
    (hDestination : s.indices 32 = destination) (hStride : s.indices 20 = d)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d * N ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d * N ≤ temporary ∨ temporary + 2 * k ≤ destination) :
    ∃ steps final, execute (embedProgram before (allPointsProgram N) after stop) steps s = some final ∧
      (embedProgram before (allPointsProgram N) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 61 * N ∧
      (∀ j < N, ∀ t < d, complexWord final.memory (destination + 2 * d * j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t) ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
        (address < destination ∨ destination + 2 * d * N ≤ address) → final.memory address = s.memory address) ∧
      final.indices 0 = k ∧ final.indices 12 = d ∧ final.indices 17 = temporary ∧
      final.indices 18 = base ∧ final.indices 20 = d ∧ final.indices 32 = destination ∧
      (∀ r, 29 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ N * (d * (25 * k + 26) + 13) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hw, hm, hf, hn, hd, ht, hb, hs, ho, hi, hr, hcost⟩ :=
    allPointsProgram_correct N p k d base temporary destination source rfl hK hD
      hTemporary hSource hDestination hStride hMemory hTempSource hDestSource hDestTemp
  have hStart : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hw, hm, hf, hn,
    hd, ht, hb, hs, ho, hi, hr, hcost⟩
  · have h := embedProgram_execute before (allPointsProgram N) after stop steps source final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (allPointsProgram N) after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomAllPoints
