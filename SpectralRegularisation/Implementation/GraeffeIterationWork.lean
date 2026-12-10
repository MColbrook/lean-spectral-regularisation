module

public import SpectralRegularisation.Implementation.GraeffeProgramCallerWork

@[expose] public section

noncomputable section
namespace NLAGraeffeIteration
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAGraeffeRootSquaring
open NLAGraeffeProgramControl NLAGraeffeProgramExecution NLAGraeffeProgramCaller
open scoped BigOperators

def stepProgram (k : ℕ) : Program := graeffeProgram (NLAToomRootProgram.rootProgram k)

def loopPrefix (k : ℕ) : Program := [
  .indexLiteral 3301 0 1,.indexLiteral 3302 1 2,
  .indexBranchLT 3301 3300 3 (3+(stepProgram k).length)]

/-- Runtime3300 is only the iteration count. The body code is fixed before
    every polynomial degree/count and before every runtime iteration count. -/
def iterationProgram (k : ℕ) : Program :=
  embedProgram (loopPrefix k) (stepProgram k) [.halt] (.indexAdd 3301 3301 3302 2)

def ready (s : MachineState) : MachineState :=
  {s with pc := 2,indices := Function.update (Function.update s.indices 3301 0) 3302 1}

theorem loopPrefix_length (k : ℕ) : (loopPrefix k).length = 3 := rfl

theorem iterationProgram_length (k : ℕ) : (iterationProgram k).length = (stepProgram k).length+4 := by
  simp [iterationProgram,embedProgram,loopPrefix_length]
  omega

theorem guard_fetch (k : ℕ) : (iterationProgram k)[2]? =
    some (.indexBranchLT 3301 3300 3 (3+(stepProgram k).length)) := rfl

theorem halt_fetch (k : ℕ) : (iterationProgram k)[3+(stepProgram k).length]? = some .halt := by
  let before := loopPrefix k++(stepProgram k).map
    (relocateInstruction 3 (.indexAdd 3301 3301 3302 2))
  have hLength : before.length = 3+(stepProgram k).length := by simp [before,loopPrefix_length]
  change (before++[.halt])[3+(stepProgram k).length]? = some .halt
  rw [←hLength,List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (iterationProgram k) 2 s = some (ready s) := by
  have h0 : (iterationProgram k)[0]? = some (.indexLiteral 3301 0 1) := rfl
  have h1 : (iterationProgram k)[1]? = some (.indexLiteral 3302 1 2) := rfl
  simp [execute,step,hpc,h0,h1,ready]

structure IterationInvariant (k m source arena : ℕ) (p : Polynomial ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = m+1
  source_eq : s.indices 15 = source
  arena_eq : s.indices 17 = arena
  words : ∀ i < m+1, readComplex s.memory source i = (rootSquareIterate p j).coeff i
  memory : ∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
    (x < arena ∨ arena+arenaWords k (m+1) ≤ x) → s.memory x = initial.memory x
  indices : ∀ r, 3303 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 33 ≤ r → s.registers r = initial.registers r

theorem ready_invariant (k m source arena : ℕ) (p : Polynomial ℂ) (s : MachineState)
    (hCount : s.indices 0 = m+1) (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    IterationInvariant k m source arena p s 0 (ready s) := by
  refine {
    count := by simpa [ready] using hCount
    source_eq := by simpa [ready] using hSource
    arena_eq := by simpa [ready] using hArena
    words := by simpa only [ready,rootSquareIterate] using hWords
    memory := by intro x hx hy;rfl
    indices := ?_
    registers := by intro r hr;rfl }
  intro r hr
  simp [ready,Function.update_of_ne (by omega : r ≠ 3301),Function.update_of_ne (by omega : r ≠ 3302)]

theorem body_execution (k m source arena K j : ℕ) (hk : 2 ≤ k)
    (p : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (initial s : MachineState)
    (hInv : IterationInvariant k m source arena p initial j s)
    (hCounter : s.indices 3301 = j) (hLimit : s.indices 3300 = K) (hOne : s.indices 3302 = 1) :
    ∃ ticks final, execute (iterationProgram k) ticks {s with pc := 3} = some final ∧
      ticks ≤ graeffeClock k (m+1) ∧
      (iterationProgram k)[final.pc]? = some (.indexAdd 3301 3301 3302 2) ∧
      final.indices 3301 = j ∧ final.indices 3300 = K ∧ final.indices 3302 = 1 ∧
      IterationInvariant k m source arena p initial (j+1) (countedLoopBump final 3301 3302 2) := by
  have hDegree : (rootSquareIterate p j).natDegree = m := by
    rw [rootSquareIterate_factorization p roots hFactor j]
    exact product_natDegree _
  obtain ⟨ticks,final,hRun,hStop,hPc,hClock,h0,h15,h17,hSign,hWords,hMemory,hIndices,hReal⟩ :=
    graeffeProgram_in_caller (loopPrefix k) [.halt] (.indexAdd 3301 3301 3302 2)
      k m source arena hk (rootSquareIterate p j) hDegree hSeparate {s with pc := 3}
      (by simp [loopPrefix_length]) hInv.count hInv.source_eq hInv.arena_eq hInv.words
  change execute (iterationProgram k) ticks {s with pc := 3} = some final at hRun
  change (iterationProgram k)[final.pc]? = some (.indexAdd 3301 3301 3302 2) at hStop
  refine ⟨ticks,final,hRun,hClock,hStop,
    (hIndices 3301 (by decide)).trans hCounter,(hIndices 3300 (by decide)).trans hLimit,
    (hIndices 3302 (by decide)).trans hOne,?_⟩
  refine {
    count := by simpa [countedLoopBump] using h0
    source_eq := by simpa [countedLoopBump] using h15
    arena_eq := by simpa [countedLoopBump] using h17
    words := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · intro i hi
    change readComplex final.memory source i = (rootSquareIterate p (j+1)).coeff i
    exact hWords i hi
  · intro x hx hy
    exact (hMemory x hx hy).trans (hInv.memory x hx hy)
  · intro r hr
    have hb : (countedLoopBump final 3301 3302 2).indices r = final.indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r ≠ 3301)]
    exact hb.trans ((hIndices r (by omega)).trans (hInv.indices r hr))
  · intro r hr;exact (hReal r hr).trans (hInv.registers r hr)

/-- The complete loop derives every child execution from ordinary current
    coefficient words. The roots here are a ghost mathematical factorization;
    neither the instruction list nor any runtime register receives them. -/
theorem iterationProgram_correct (k m source arena K : ℕ) (hk : 2 ≤ k)
    (p : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena) (hK : s.indices 3300 = K)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (iterationProgram k) ticks s = some final ∧ Halted (iterationProgram k) final ∧
      final.pc = 3+(stepProgram k).length ∧ ticks ≤ K*(graeffeClock k (m+1)+2)+3 ∧
      final.indices 3300 = K ∧ final.indices 3301 = K ∧
      final.indices 0 = m+1 ∧ final.indices 15 = source ∧ final.indices 17 = arena ∧
      (∀ i < m+1, readComplex final.memory source i = (rootSquareIterate p K).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 3303 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 33 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant k m source arena p s hCount hSource hArena hWords
  obtain ⟨t,final,hRun,hPc,hCounter,hLimit,hOne,hInv,hClock⟩ :=
    countedLoop_execution_at (iterationProgram k) 3301 3300 3302 2 3 (3+(stepProgram k).length)
      K (graeffeClock k (m+1)) (by decide) (by decide) (guard_fetch k)
      (IterationInvariant k m source arena p s)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution k m source arena K j hk p roots hFactor hSeparate s current hCurrent hc hl ho)
      K 0 (ready s) (by omega) rfl (by simp [ready]) (by simpa [ready] using hK)
      (by simp [ready]) hInit
  have hTrace : execute (iterationProgram k) (2+t) s = some final := by
    rw [execute_add,setup_execute k s hpc,Option.bind_some];exact hRun
  have hHalt : Halted (iterationProgram k) final := by
    change (iterationProgram k)[final.pc]? = some .halt
    rw [hPc];exact halt_fetch k
  exact ⟨2+t,final,hTrace,hHalt,hPc,by omega,hLimit,hCounter,hInv.count,hInv.source_eq,hInv.arena_eq,
    hInv.words,hInv.memory,hInv.indices,hInv.registers⟩

end NLAGraeffeIteration
end
