module

public import SpectralRegularisation.Implementation.GraeffeScheduledProgramWork

@[expose] public section

noncomputable section
namespace NLAGraeffeScheduledCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAGraeffeProgramExecution NLARootSquaringSchedule NLAGraeffeScheduledProgram
open scoped BigOperators

theorem poweredProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source arena : ℕ) (hk : 2 ≤ k) (p : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (embedProgram before (poweredProgram k) after stop) ticks s = some final ∧
      (embedProgram before (poweredProgram k) after stop)[final.pc]? = some stop ∧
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
  obtain ⟨ticks,final,hRun,hHalt,hClock,hK,hN,hLower,hPos,hUpper,hLeast,h0,h15,h17,hWordsOut,hMemory,hIndices,hReal⟩ :=
    poweredProgram_correct k m source arena hk p roots hFactor hSeparate {s with pc := 0}
      rfl hCount hSource hArena hWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (poweredProgram k) after stop ticks {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (poweredProgram k) after stop final hHalt,
    hClock,hK,hN,hLower,hPos,hUpper,hLeast,h0,h15,h17,hWordsOut,hMemory,hIndices,hReal⟩

end NLAGraeffeScheduledCaller
end
