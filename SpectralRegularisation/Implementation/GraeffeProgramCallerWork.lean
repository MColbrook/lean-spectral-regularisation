module

public import SpectralRegularisation.Implementation.GraeffeProgramExecutionWork

@[expose] public section

noncomputable section
namespace NLAGraeffeProgramCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAGraeffeProgramControl NLAGraeffeProgramExecution

theorem graeffeProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source arena : ℕ) (hk : 2 ≤ k) (p : Polynomial ℂ) (hDegree : p.natDegree = m)
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final,
      execute (embedProgram before (graeffeProgram (NLAToomRootProgram.rootProgram k)) after stop) ticks s = some final ∧
      (embedProgram before (graeffeProgram (NLAToomRootProgram.rootProgram k)) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(60+(NLAToomRootProgram.rootProgram k).length) ∧
      ticks ≤ graeffeClock k (m+1) ∧
      final.indices 0 = m+1 ∧ final.indices 15 = source ∧ final.indices 17 = arena ∧
      final.registers 32 = (-1 : ℝ)^m ∧
      (∀ i < m+1, readComplex final.memory source i = (NLAGraeffeRootSquaring.rootSquare p).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 3107 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 33 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,h0,h15,h17,hSign,hWordsOut,hMemory,hIndices,hReal⟩ :=
    graeffeProgram_correct k m source arena hk p hDegree hSeparate {s with pc := 0}
      rfl hCount hSource hArena hWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (graeffeProgram (NLAToomRootProgram.rootProgram k)) after stop
    ticks {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (graeffeProgram (NLAToomRootProgram.rootProgram k)) after stop final hHalt,
    congrArg (before.length+·) hPc,hClock,h0,h15,h17,hSign,hWordsOut,hMemory,hIndices,hReal⟩

end NLAGraeffeProgramCaller
end
