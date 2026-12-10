module

public import SpectralRegularisation.Implementation.GraeffeIterationWork
public import SpectralRegularisation.Implementation.RootSquaringScheduleWork

@[expose] public section

noncomputable section
namespace NLAGraeffeScheduledProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAGraeffeRootSquaring
open NLAGraeffeProgramControl NLAGraeffeProgramExecution NLAGraeffeIteration NLARootSquaringSchedule
open scoped BigOperators

def beforeIteration : Program := scheduleProgram.map (relocateInstruction 0 (.indexLiteral 3404 0 17))

def poweredProgram (k : ℕ) : Program := embedProgram beforeIteration (iterationProgram k) [] .halt

theorem beforeIteration_length : beforeIteration.length = 17 := by
  simp only [beforeIteration,List.length_map,scheduleProgram_length]

theorem poweredProgram_length (k : ℕ) : (poweredProgram k).length = 21+(stepProgram k).length := by
  simp [poweredProgram,embedProgram,beforeIteration_length,iterationProgram_length]
  omega

theorem program_as_schedule (k : ℕ) : poweredProgram k = embedProgram [] scheduleProgram
    ((iterationProgram k).map (relocateInstruction 17 .halt)) (.indexLiteral 3404 0 17) := by
  simp [poweredProgram,embedProgram,beforeIteration,beforeIteration_length,scheduleProgram_length]

def prepared (s : MachineState) : MachineState :=
  {s with pc := 17,indices := Function.update s.indices 3404 0}

theorem schedule_bridge_execute (k : ℕ) (s : MachineState)
    (hFetch : (poweredProgram k)[s.pc]? = some (.indexLiteral 3404 0 17)) :
    execute (poweredProgram k) 1 s = some (prepared s) := by
  simp [execute,step,hFetch,prepared]

/-- The roots and their factorization are mathematical interpretation only.
    Actual inputs are count0=m+1, source15, arena17 and coefficient words.
    In particular the iteration count and power are computed by this code. -/
theorem poweredProgram_correct (k m source arena : ℕ) (hk : 2 ≤ k)
    (p : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (poweredProgram k) ticks s = some final ∧ Halted (poweredProgram k) final ∧
      ticks ≤ exponent m*(graeffeClock k (m+1)+5)+18 ∧
      final.indices 3300 = exponent m ∧ final.indices 3405 = rootPower m ∧
      threshold m ≤ final.indices 3405 ∧ 0 < final.indices 3405 ∧
      final.indices 3405 < 2*max 1 (threshold m) ∧
      (∀ j : ℕ, threshold m ≤ 2^j → final.indices 3300 ≤ j ∧ final.indices 3405 ≤ 2^j) ∧
      final.indices 0 = m+1 ∧ final.indices 15 = source ∧ final.indices 17 = arena ∧
      (∀ i < m+1, readComplex final.memory source i =
        (∏ j, (Polynomial.X-Polynomial.C (roots j^(rootPower m)))).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 3406 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 33 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨a,haRun,haHalt,haPc,haK,haN,haLower,haPos,haUpper,haLeast,haCount,ha15,ha17,
      haMemory,haReal,haIndices⟩ := scheduleProgram_correct m s hpc hCount
  have hSourceRun := embedProgram_execute [] scheduleProgram
    ((iterationProgram k).map (relocateInstruction 17 .halt)) (.indexLiteral 3404 0 17)
    (3*exponent m+14) s a haRun
  have hStart : relocateState 0 s = s := by simp [relocateState]
  have hEnd : relocateState 0 a = a := by simp [relocateState]
  simp only [List.length_nil,hStart,hEnd] at hSourceRun
  rw [←program_as_schedule k] at hSourceRun
  have hFetch := embedProgram_halt_target [] scheduleProgram
    ((iterationProgram k).map (relocateInstruction 17 .halt)) (.indexLiteral 3404 0 17) a haHalt
  simp only [List.length_nil,hEnd] at hFetch
  rw [←program_as_schedule k] at hFetch
  have hBridge := schedule_bridge_execute k a hFetch
  have hPreparedCount : (prepared a).indices 0 = m+1 := by simpa [prepared] using haCount
  have hPrepared15 : (prepared a).indices 15 = source := by simpa [prepared,hSource] using ha15
  have hPrepared17 : (prepared a).indices 17 = arena := by simpa [prepared,hArena] using ha17
  have hPreparedK : (prepared a).indices 3300 = exponent m := by simpa [prepared] using haK
  obtain ⟨ti,b,hbRun,hbHalt,hbPc,hbClock,hbK,hbCounter,hbCount,hb15,hb17,hbWords,hbMemory,hbIndices,hbReal⟩ :=
    iterationProgram_correct k m source arena (exponent m) hk p roots hFactor hSeparate
      {prepared a with pc := 0} rfl hPreparedCount hPrepared15 hPrepared17 hPreparedK
      (by intro i hi;change readComplex a.memory source i = _;rw [haMemory];exact hWords i hi)
  have hPreparedStart : relocateState beforeIteration.length {prepared a with pc := 0} = prepared a := by
    change {prepared a with pc := beforeIteration.length+0} = prepared a
    rw [beforeIteration_length,Nat.add_zero];rfl
  have hLoop := embedProgram_execute beforeIteration (iterationProgram k) [] .halt
    ti {prepared a with pc := 0} b hbRun
  rw [hPreparedStart] at hLoop
  change execute (poweredProgram k) ti (prepared a) = some (relocateState beforeIteration.length b) at hLoop
  have hTrace : execute (poweredProgram k) ((3*exponent m+14)+1+ti) s =
      some (relocateState beforeIteration.length b) := by
    rw [execute_add,execute_add,hSourceRun,Option.bind_some,hBridge,Option.bind_some,hLoop]
  have hHalt := embedProgram_halt_target beforeIteration (iterationProgram k) [] .halt b hbHalt
  have hN : b.indices 3405 = rootPower m := by
    rw [hbIndices 3405 (by decide)]
    simpa [prepared] using haN
  refine ⟨_,relocateState beforeIteration.length b,hTrace,hHalt,?_,hbK,hN,?_,?_,?_,?_,hbCount,hb15,hb17,?_,?_,?_,?_⟩
  all_goals try dsimp only [relocateState]
  · nlinarith only [hbClock]
  · rw [hN];exact threshold_le_rootPower m
  · rw [hN];exact rootPower_positive m
  · rw [hN];rw [haN] at haUpper;exact haUpper
  · intro j hj
    obtain ⟨hKj,hNj⟩ := haLeast j hj
    rw [hbK,hN]
    exact ⟨by simpa only [haK] using hKj,by simpa only [haN] using hNj⟩
  · intro i hi
    change readComplex b.memory source i = _
    rw [hbWords i hi,rootSquareIterate_factorization p roots hFactor (exponent m)]
    rfl
  · intro x hx hy
    change b.memory x = s.memory x
    rw [hbMemory x hx hy]
    exact congrFun haMemory x
  · intro r hr
    change b.indices r = s.indices r
    rw [hbIndices r (by omega)]
    change (prepared a).indices r = s.indices r
    rw [show (prepared a).indices r = a.indices r by
      simp [prepared,Function.update_of_ne (by omega : r ≠ 3404)]]
    exact haIndices r hr
  · intro r hr
    change b.registers r = s.registers r
    rw [hbReal r hr]
    exact congrFun haReal r

end NLAGraeffeScheduledProgram
end
