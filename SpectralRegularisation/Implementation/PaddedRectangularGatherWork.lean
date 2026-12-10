module

public import SpectralRegularisation.Implementation.RectangularTileExecutionWork
public import SpectralRegularisation.Implementation.RectangularTileGeometryWork

@[expose] public section

noncomputable section
namespace NLAPaddedRectangularGather
open DeterministicSpectralRegularisation NLARectangularTileMachine
open NLARectangularTileExecution NLARectangularTileGeometry

structure GatherLayout (side : ℕ) (s : MachineState) : Prop where
  rows : s.indices 24 = side
  columns : s.indices 25 = side
  rowOrigin : s.indices 26 = 0
  columnOrigin : s.indices 27 = 0

def paddedCell (initial : MachineState) (row column : ℕ) : ℂ :=
  if initial.indices 22+row < initial.indices 20 ∧ initial.indices 23+column < initial.indices 21 then
    readCell initial.memory (initial.indices 15) (initial.indices 21)
      (initial.indices 22+row) (initial.indices 23+column)
  else 0

structure PrefixInvariant (initial : MachineState) (side count : ℕ) (s : MachineState) : Prop where
  count_le : count ≤ side*side
  side_eq : s.indices 0 = side
  one : s.indices 3 = 1
  two : s.indices 4 = 2
  layout : ∀ i, 11 ≤ i → s.indices i = initial.indices i
  values : ∀ r < side, ∀ c < side, r*side+c < count →
    readCell s.memory (initial.indices 16) side r c = paddedCell initial r c
  memory : ∀ x, x < initial.indices 16 ∨ initial.indices 16+2*count ≤ x → s.memory x = initial.memory x

theorem PrefixInvariant.transfer {initial s t : MachineState} {side count : ℕ}
    (h : PrefixInvariant initial side count s) (hm : t.memory = s.memory)
    (h0 : t.indices 0 = s.indices 0) (h3 : t.indices 3 = s.indices 3) (h4 : t.indices 4 = s.indices 4)
    (hi : ∀ i, 11 ≤ i → t.indices i = s.indices i) : PrefixInvariant initial side count t := by
  refine ⟨h.count_le,h0.trans h.side_eq,h3.trans h.one,h4.trans h.two,?_,?_,?_⟩
  · intro i hi';exact (hi i hi').trans (h.layout i hi')
  · intro r hr c hc hk;rw [hm];exact h.values r hr c hc hk
  · intro x hx;rw [hm];exact h.memory x hx

theorem current_input_eq (initial s : MachineState) (side count row column : ℕ)
    (h : PrefixInvariant initial side count s) (hr : s.indices 1 = row) (hc : s.indices 2 = column)
    (hSeparate : initial.indices 15+2*initial.indices 20*initial.indices 21 ≤ initial.indices 16 ∨
      initial.indices 16+2*side*side ≤ initial.indices 15) : inputCell s = paddedCell initial row column := by
  have hm (i : ℕ) (hi : 11 ≤ i) := h.layout i hi
  have hSourceWord (hValid : initial.indices 22+row < initial.indices 20 ∧
      initial.indices 23+column < initial.indices 21) (bit : ℕ) (hBit : bit < 2) :
      s.memory (address (initial.indices 15) (initial.indices 21)
        (initial.indices 22+row) (initial.indices 23+column)+bit) =
      initial.memory (address (initial.indices 15) (initial.indices 21)
        (initial.indices 22+row) (initial.indices 23+column)+bit) := by
    apply h.memory
    have hBound := address_word_bounds (initial.indices 15) (initial.indices 20) (initial.indices 21)
      (initial.indices 22+row) (initial.indices 23+column) bit hValid.1 hValid.2 hBit
    have hCount := h.count_le
    rcases hSeparate with hBefore|hAfter
    · exact Or.inl (hBound.2.trans_le hBefore)
    · exact Or.inr (by nlinarith only [hBound.1,hAfter,hCount])
  simp only [inputCell,sourceValid,sourceAddress,hr,hc,
    hm 15 (by decide),hm 20 (by decide),hm 21 (by decide),hm 22 (by decide),hm 23 (by decide),
    paddedCell,readCell,address]
  split_ifs with hValid
  · apply Complex.ext
    · exact hSourceWord hValid 0 (by decide)
    · exact hSourceWord hValid 1 (by decide)
  · rfl

theorem body_prefix_invariant (initial s : MachineState) (side row column : ℕ)
    (hLayout : GatherLayout side initial)
    (h : PrefixInvariant initial side (row*side+column) s)
    (hr : s.indices 1 = row) (hc : s.indices 2 = column) (hRow : row < side) (hColumn : column < side)
    (hSeparate : initial.indices 15+2*initial.indices 20*initial.indices 21 ≤ initial.indices 16 ∨
      initial.indices 16+2*side*side ≤ initial.indices 15) :
    PrefixInvariant initial side (row*side+column+1) (bodyResult s) := by
  have hD : destinationValid s := by
    simp [destinationValid,hr,hc,h.layout 24 (by decide),h.layout 25 (by decide),
      h.layout 26 (by decide),h.layout 27 (by decide),hLayout.rows,hLayout.columns,
      hLayout.rowOrigin,hLayout.columnOrigin,hRow,hColumn]
  have hAddress : destinationAddress s = initial.indices 16+2*(row*side+column) := by
    simp [destinationAddress,hr,hc,h.layout 16 (by decide),h.layout 25 (by decide),
      h.layout 26 (by decide),h.layout 27 (by decide),hLayout.columns,hLayout.rowOrigin,hLayout.columnOrigin]
  have hCell := current_input_eq initial s side (row*side+column) row column h hr hc hSeparate
  have hIndex := rectangular_index_lt side side row column hRow hColumn
  refine ⟨by omega,(body_indices s 0 (by decide)).trans h.side_eq,
    (body_indices s 3 (by decide)).trans h.one,(body_indices s 4 (by decide)).trans h.two,?_,?_,?_⟩
  · intro i hi;exact (body_indices s i (Or.inr (by omega))).trans (h.layout i hi)
  · intro r hR c hC hProcessed
    by_cases hOld : r*side+c < row*side+column
    · have hFirst : (bodyResult s).memory (address (initial.indices 16) side r c) =
          s.memory (address (initial.indices 16) side r c) := by
        apply body_memory_outside s h.one h.two
        intro hD'
        rw [hAddress]
        dsimp only [address]
        omega
      have hSecond : (bodyResult s).memory (address (initial.indices 16) side r c+1) =
          s.memory (address (initial.indices 16) side r c+1) := by
        apply body_memory_outside s h.one h.two
        intro hD'
        rw [hAddress]
        dsimp only [address]
        omega
      change (⟨(bodyResult s).memory (address (initial.indices 16) side r c),
        (bodyResult s).memory (address (initial.indices 16) side r c+1)⟩ : ℂ) = _
      rw [hFirst,hSecond]
      exact h.values r hR c hC hOld
    · have hEqual : r*side+c = row*side+column := by omega
      have hPair := rectangular_index_injective side r c row column hC hColumn hEqual
      rcases hPair with ⟨rfl,rfl⟩
      have hValue := body_value s h.one h.two hD
      rw [hAddress,hCell] at hValue
      exact hValue
  · intro x hx
    have hBody : (bodyResult s).memory x = s.memory x := by
      apply body_memory_outside s h.one h.two
      intro hD'
      rw [hAddress]
      omega
    exact hBody.trans (h.memory x (by omega))

theorem columnFold_invariant (initial : MachineState) (side remaining row column : ℕ) (s : MachineState)
    (hLayout : GatherLayout side initial)
    (hSeparate : initial.indices 15+2*initial.indices 20*initial.indices 21 ≤ initial.indices 16 ∨
      initial.indices 16+2*side*side ≤ initial.indices 15)
    (h : PrefixInvariant initial side (row*side+column) s)
    (hr : s.indices 1 = row) (hc : s.indices 2 = column) (hRow : row < side)
    (hRemaining : column+remaining = side) :
    PrefixInvariant initial side ((row+1)*side) (columnFold remaining s) := by
  induction remaining generalizing column s with
  | zero =>
      have hCount : (row+1)*side = row*side+column := by nlinarith only [hRemaining]
      change PrefixInvariant initial side ((row+1)*side) {s with pc := 31}
      rw [hCount]
      exact h.transfer rfl rfl rfl rfl (by intro i hi;rfl)
  | succ remaining ih =>
      have hColumn : column < side := by omega
      have hBody := body_prefix_invariant initial s side row column hLayout h hr hc hRow hColumn hSeparate
      let next := advanceColumn (bodyResult s)
      have hNext : PrefixInvariant initial side (row*side+(column+1)) next := by
        have hTransfer : PrefixInvariant initial side (row*side+column+1) next :=
          hBody.transfer rfl (by simp [next,advanceColumn]) (by simp [next,advanceColumn])
            (by simp [next,advanceColumn]) (by intro i hi;simp [next,advanceColumn,show i ≠ 2 by omega])
        simpa only [Nat.add_assoc] using hTransfer
      have hNextRow : next.indices 1 = row := by
        simp [next,advanceColumn,body_indices s 1 (by decide),hr]
      have hNextColumn : next.indices 2 = column+1 := by
        simp [next,advanceColumn,body_indices s 2 (by decide),body_indices s 3 (by decide),hc,h.one]
      exact ih (column+1) next hNext hNextRow hNextColumn (by omega)

theorem rowFold_invariant (initial : MachineState) (side remaining row : ℕ) (s : MachineState)
    (hLayout : GatherLayout side initial)
    (hSeparate : initial.indices 15+2*initial.indices 20*initial.indices 21 ≤ initial.indices 16 ∨
      initial.indices 16+2*side*side ≤ initial.indices 15)
    (h : PrefixInvariant initial side (row*side) s) (hr : s.indices 1 = row)
    (hRemaining : row+remaining = side) :
    PrefixInvariant initial side (side*side) (rowFold side remaining s) := by
  induction remaining generalizing row s with
  | zero =>
      have hRow : row = side := by omega
      change PrefixInvariant initial side (side*side) {s with pc := 32}
      rw [hRow] at h
      exact h.transfer (t := {s with pc := 32}) rfl rfl rfl rfl (by intro i hi;rfl)
  | succ remaining ih =>
      have hRow : row < side := by omega
      have hReset : PrefixInvariant initial side (row*side+0) (resetColumn s) := by
        have hTransfer : PrefixInvariant initial side (row*side) (resetColumn s) :=
          h.transfer rfl (by simp [resetColumn]) (by simp [resetColumn]) (by simp [resetColumn])
            (by intro i hi;simp [resetColumn,show i ≠ 2 by omega])
        simpa only [Nat.add_zero] using hTransfer
      have hColumns := columnFold_invariant initial side side row 0 (resetColumn s) hLayout hSeparate hReset
        (by simpa [resetColumn] using hr) (by simp [resetColumn]) hRow (by omega)
      let next := advanceRow (columnFold side (resetColumn s))
      have hNext : PrefixInvariant initial side ((row+1)*side) next :=
        hColumns.transfer rfl (by simp [next,advanceRow]) (by simp [next,advanceRow])
          (by simp [next,advanceRow]) (by intro i hi;simp [next,advanceRow,show i ≠ 1 by omega])
      obtain ⟨ticks,he,ht,hp,h2,h0,h3,h4,h1,hi',hr'⟩ := columnFold_execution side side (resetColumn s)
        rfl hReset.side_eq hReset.one hReset.two (by simp [resetColumn])
      have hNextRow : next.indices 1 = row+1 := by
        change (columnFold side (resetColumn s)).indices 1+(columnFold side (resetColumn s)).indices 3 = _
        rw [h1,h3]
        change s.indices 1+1 = row+1
        exact congrArg (·+1) hr
      exact ih (row+1) next hNext hNextRow (by omega)

theorem ready_invariant (side : ℕ) (s : MachineState) (hSide : s.indices 0 = side) :
    PrefixInvariant s side 0 (ready s) := by
  refine ⟨by omega,by simpa [ready] using hSide,by simp [ready],by simp [ready],?_,?_,?_⟩
  · intro i hi
    simp [ready,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega]
  · intro r hr c hc hIndex
    omega
  · intro x hx
    rfl

/-- Actual ordinary-memory zero-padded rectangular gather. The source is a
row-major rows×columns array; no padded tile or entry oracle is an input. -/
theorem padded_gather_correct (side : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hSide : s.indices 0 = side) (hLayout : GatherLayout side s)
    (hSeparate : s.indices 15+2*s.indices 20*s.indices 21 ≤ s.indices 16 ∨
      s.indices 16+2*side*side ≤ s.indices 15) :
    ∃ ticks final, execute tileProgram ticks s = some final ∧ Halted tileProgram final ∧
      final.pc = 32 ∧ ticks ≤ 28*side*side+4 ∧
      (∀ r < side, ∀ c < side, readCell final.memory (s.indices 16) side r c = paddedCell s r c) ∧
      (∀ x, x < s.indices 16 ∨ s.indices 16+2*side*side ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 11 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,he,hh,ht,hp,h0,hi,hr⟩ := tileProgram_execution side s hpc hSide
  have hReady : PrefixInvariant s side (0*side) (ready s) := by simpa using ready_invariant side s hSide
  have hFinal := rowFold_invariant s side side 0 (ready s) hLayout hSeparate hReady
    (by simp [ready]) (by omega)
  refine ⟨ticks,rowFold side side (ready s),he,hh,hp,?_,?_,?_,hi,hr⟩
  · have hSquare := Nat.le_mul_self side
    nlinarith only [ht,hSquare]
  · intro r hR c hC
    exact hFinal.values r hR c hC (rectangular_index_lt side side r c hR hC)
  · intro x hx
    exact hFinal.memory x (by simpa only [Nat.mul_assoc] using hx)

theorem padded_gather_in_caller (before after : Program) (stop : Instruction)
    (side : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hSide : s.indices 0 = side) (hLayout : GatherLayout side s)
    (hSeparate : s.indices 15+2*s.indices 20*s.indices 21 ≤ s.indices 16 ∨
      s.indices 16+2*side*side ≤ s.indices 15) :
    ∃ ticks final, execute (embedProgram before tileProgram after stop) ticks s = some final ∧
      (embedProgram before tileProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+32 ∧ ticks ≤ 28*side*side+4 ∧
      (∀ r < side, ∀ c < side, readCell final.memory (s.indices 16) side r c = paddedCell s r c) ∧
      (∀ x, x < s.indices 16 ∨ s.indices 16+2*side*side ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 11 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  have hLayoutSource : GatherLayout side source :=
    ⟨hLayout.rows,hLayout.columns,hLayout.rowOrigin,hLayout.columnOrigin⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hValue,hm,hi,hr⟩ :=
    padded_gather_correct side source rfl hSide hLayoutSource hSeparate
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before tileProgram after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before tileProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hValue,hm,hi,hr⟩

end NLAPaddedRectangularGather
