module

public import SpectralRegularisation.Implementation.RectangularTileMachineWork

@[expose] public section

noncomputable section
namespace NLARectangularTileExecution
open DeterministicSpectralRegularisation NLARectangularTileMachine

def advanceColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 2 (s.indices 2+s.indices 3)}

def resetColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 2 0}

def advanceRow (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update s.indices 1 (s.indices 1+s.indices 3)}

def columnFold : ℕ → MachineState → MachineState
  | 0,s => {s with pc := 31}
  | remaining+1,s => columnFold remaining (advanceColumn (bodyResult s))

def rowFold (side : ℕ) : ℕ → MachineState → MachineState
  | 0,s => {s with pc := 32}
  | remaining+1,s => rowFold side remaining (advanceRow (columnFold side (resetColumn s)))

theorem body_with_pc (s : MachineState) (pc : ℕ) : bodyResult {s with pc := pc} = bodyResult s := by
  rfl

theorem columnFold_execution (side remaining : ℕ) (s : MachineState) (hpc : s.pc = 5)
    (hSide : s.indices 0 = side) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2)
    (hRemaining : s.indices 2+remaining = side) :
    ∃ ticks, execute tileProgram ticks s = some (columnFold remaining s) ∧ ticks ≤ 24*remaining+1 ∧
      (columnFold remaining s).pc = 31 ∧ (columnFold remaining s).indices 2 = side ∧
      (columnFold remaining s).indices 0 = side ∧ (columnFold remaining s).indices 3 = 1 ∧
      (columnFold remaining s).indices 4 = 2 ∧ (columnFold remaining s).indices 1 = s.indices 1 ∧
      (∀ i, 11 ≤ i → (columnFold remaining s).indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → (columnFold remaining s).registers i = s.registers i) := by
  induction remaining generalizing s with
  | zero =>
      have hNot : ¬s.indices 2 < s.indices 0 := by omega
      refine ⟨1,?_,by decide,rfl,by simpa only [columnFold,Nat.add_zero] using hRemaining,hSide,hOne,hTwo,rfl,?_,?_⟩
      · simp [execute,step,tileProgram,hpc,hNot,columnFold]
      · intro i hi; rfl
      · intro i hi; rfl
  | succ remaining ih =>
      have hLess : s.indices 2 < s.indices 0 := by omega
      have hGuard : execute tileProgram 1 s = some {s with pc := 6} := by
        simp [execute,step,tileProgram,hpc,hLess]
      obtain ⟨tBody,heBody,htBody⟩ := body_execute {s with pc := 6} rfl hOne hTwo
      rw [body_with_pc] at heBody
      let next := advanceColumn (bodyResult s)
      have hBump : execute tileProgram 1 (bodyResult s) = some next := by
        simp [execute,step,tileProgram,body_pc,advanceColumn,next]
      have hNext0 : next.indices 0 = side := by
        simp [next,advanceColumn,body_indices s 0 (by decide),hSide]
      have hNext1 : next.indices 1 = s.indices 1 := by
        simp [next,advanceColumn,body_indices s 1 (by decide)]
      have hNext2 : next.indices 2 = s.indices 2+1 := by
        simp [next,advanceColumn,body_indices s 2 (by decide),body_indices s 3 (by decide),hOne]
      have hNext3 : next.indices 3 = 1 := by
        simp [next,advanceColumn,body_indices s 3 (by decide),hOne]
      have hNext4 : next.indices 4 = 2 := by
        simp [next,advanceColumn,body_indices s 4 (by decide),hTwo]
      obtain ⟨tTail,heTail,htTail,hp,h2,h0,h3,h4,h1,hi,hr⟩ :=
        ih next rfl hNext0 hNext3 hNext4 (by omega)
      refine ⟨1+(tBody+(1+tTail)),?_,by omega,hp,h2,h0,h3,h4,h1.trans hNext1,?_,?_⟩
      · change execute tileProgram (1+(tBody+(1+tTail))) s = some (columnFold remaining next)
        rw [execute_add,hGuard,Option.bind_some,execute_add,heBody,Option.bind_some,
          execute_add,hBump,Option.bind_some]
        exact heTail
      · intro i hi'
        exact (hi i hi').trans (by simpa [next,advanceColumn,show i ≠ 2 by omega] using body_indices s i (Or.inr (by omega)))
      · intro i hi'
        exact (hr i hi').trans (body_registers s i hi')

theorem rowFold_execution (side remaining : ℕ) (s : MachineState) (hpc : s.pc = 3)
    (hSide : s.indices 0 = side) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2)
    (hRemaining : s.indices 1+remaining = side) :
    ∃ ticks, execute tileProgram ticks s = some (rowFold side remaining s) ∧ ticks ≤ remaining*(24*side+4)+1 ∧
      (rowFold side remaining s).pc = 32 ∧ (rowFold side remaining s).indices 1 = side ∧
      (rowFold side remaining s).indices 0 = side ∧ (rowFold side remaining s).indices 3 = 1 ∧
      (rowFold side remaining s).indices 4 = 2 ∧
      (∀ i, 11 ≤ i → (rowFold side remaining s).indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → (rowFold side remaining s).registers i = s.registers i) := by
  induction remaining generalizing s with
  | zero =>
      have hNot : ¬s.indices 1 < s.indices 0 := by omega
      refine ⟨1,?_,by simp,rfl,by simpa only [rowFold,Nat.add_zero] using hRemaining,hSide,hOne,hTwo,?_,?_⟩
      · simp [execute,step,tileProgram,hpc,hNot,rowFold]
      · intro i hi; rfl
      · intro i hi; rfl
  | succ remaining ih =>
      have hLess : s.indices 1 < s.indices 0 := by omega
      have hPrefix : execute tileProgram 2 s = some (resetColumn s) := by
        simp [execute,step,tileProgram,hpc,hLess,resetColumn]
      have hReset0 : (resetColumn s).indices 0 = side := by simpa [resetColumn] using hSide
      have hReset3 : (resetColumn s).indices 3 = 1 := by simpa [resetColumn] using hOne
      have hReset4 : (resetColumn s).indices 4 = 2 := by simpa [resetColumn] using hTwo
      obtain ⟨tColumn,heColumn,htColumn,hpColumn,h2Column,h0Column,h3Column,h4Column,h1Column,hiColumn,hrColumn⟩ :=
        columnFold_execution side side (resetColumn s) rfl hReset0 hReset3 hReset4 (by simp [resetColumn])
      let next := advanceRow (columnFold side (resetColumn s))
      have hBump : execute tileProgram 1 (columnFold side (resetColumn s)) = some next := by
        simp [execute,step,tileProgram,hpColumn,next,advanceRow]
      have hNext0 : next.indices 0 = side := by simpa [next,advanceRow] using h0Column
      have hNext1 : next.indices 1 = s.indices 1+1 := by
        change (columnFold side (resetColumn s)).indices 1+(columnFold side (resetColumn s)).indices 3 = _
        rw [h1Column,h3Column]
        simp [resetColumn]
      have hNext3 : next.indices 3 = 1 := by simpa [next,advanceRow] using h3Column
      have hNext4 : next.indices 4 = 2 := by simpa [next,advanceRow] using h4Column
      obtain ⟨tTail,heTail,htTail,hp,h1,h0,h3,h4,hi,hr⟩ := ih next rfl hNext0 hNext3 hNext4 (by omega)
      refine ⟨2+(tColumn+(1+tTail)),?_,by nlinarith only [htColumn,htTail],hp,h1,h0,h3,h4,?_,?_⟩
      · change execute tileProgram (2+(tColumn+(1+tTail))) s = some (rowFold side remaining next)
        rw [execute_add,hPrefix,Option.bind_some,execute_add,heColumn,Option.bind_some,
          execute_add,hBump,Option.bind_some]
        exact heTail
      · intro i hi'
        have hNext : next.indices i = s.indices i := by
          simpa [next,advanceRow,resetColumn,show i ≠ 1 by omega,show i ≠ 2 by omega] using hiColumn i hi'
        exact (hi i hi').trans hNext
      · intro i hi'
        exact (hr i hi').trans (hrColumn i hi')

/-- Every nested-loop iteration is derived from the raw state and checked
body. This endpoint is execution/cost/frames; whole-array semantic refinement
to a padded gather or clipped scatter is established separately. -/
theorem tileProgram_execution (side : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hSide : s.indices 0 = side) :
    ∃ ticks, execute tileProgram ticks s = some (rowFold side side (ready s)) ∧
      Halted tileProgram (rowFold side side (ready s)) ∧ ticks ≤ 24*side*side+4*side+4 ∧
      (rowFold side side (ready s)).pc = 32 ∧ (rowFold side side (ready s)).indices 0 = side ∧
      (∀ i, 11 ≤ i → (rowFold side side (ready s)).indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → (rowFold side side (ready s)).registers i = s.registers i) := by
  obtain ⟨ticks,he,ht,hp,h1,h0,h3,h4,hi,hr⟩ :=
    rowFold_execution side side (ready s) rfl (by simpa [ready] using hSide)
      (by simp [ready]) (by simp [ready]) (by simp [ready])
  refine ⟨3+ticks,?_,?_,by nlinarith only [ht],hp,h0,?_,hr⟩
  · rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  · change tileProgram[(rowFold side side (ready s)).pc]? = some .halt
    rw [hp]
    rfl
  · intro i hi'
    simpa [ready,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega] using hi i hi'

end NLARectangularTileExecution
