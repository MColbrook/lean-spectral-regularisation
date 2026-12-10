module

public import SpectralRegularisation.Implementation.GraeffeHullExecutionWork

@[expose] public section

noncomputable section
namespace NLAGraeffeHullCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLAHullWordStack
open NLAGraeffeHullExecution NLAGraeffeProgramExecution NLARootSquaringSchedule
open scoped BigOperators

theorem program_in_caller (before after : Program) (stop : Instruction)
    (k m source arena : ℕ) (hk : 2 ≤ k) (p : ℂ[X]) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = m+1) (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final vertices, execute (embedProgram before (program k) after stop) ticks s = some final ∧
      (embedProgram before (program k) after stop)[final.pc]? = some stop ∧
      ticks ≤ clock k m ∧ final.indices 3405 = rootPower m ∧
      final.indices 170 = vertices.length ∧ final.indices 171 = hullBase k (m+1) arena ∧
      StackRep final.memory (hullBase k (m+1) arena) vertices ∧
      vertices.map toLogVertex = (NLACoefficientHull.coefficientHull
        (NLARootZeroSplit.powerFactor roots (rootPower m))).map
          (NLAHullIndexShift.shift (NLARootZeroSplit.zeroCount roots)) ∧
      vertices.length ≤ m+1 ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < m+1 ∧ v.2 = Complex.normSq
        ((∏ j, (Polynomial.X-Polynomial.C (roots j^(rootPower m)))).coeff v.1)) ∧
      (∀ i < m+1, readComplex final.memory source i =
        (∏ j, (Polynomial.X-Polynomial.C (roots j^(rootPower m)))).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) →
        (x < hullBase k (m+1) arena ∨ hullBase k (m+1) arena+2*(m+1) ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 3503 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,final,vertices,hRun,hHalt,hClock,hN,hCountF,hStack,hRep,hHull,hBound,hInfo,hValues,hMemory,hIndices,hReal⟩ :=
    program_correct k m source arena hk p roots hFactor hSeparate {s with pc := 0} rfl hCount hSource hArena hWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (program k) after stop ticks {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,vertices,hAll,
    embedProgram_halt_target before (program k) after stop final hHalt,
    hClock,hN,hCountF,hStack,hRep,hHull,hBound,hInfo,hValues,hMemory,hIndices,hReal⟩

end NLAGraeffeHullCaller
end
