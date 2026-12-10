module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientFrameWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientValueWork

@[expose] public section

/-! Actual pointer/counter and accumulated-sum invariants. No desired
trace, accuracy, phase or execution certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation NLAPolynomialDegree

structure Outer (initial : MachineState) (i : ℕ) (s : MachineState) : Prop
    extends Stable initial s where
  counter : s.indices 118023=i
  matrix_pointer : s.indices 118020=initial.indices 118000+2*(i*order initial)
  column_pointer : s.indices 118021=initial.indices 118001+2*i
  value : outerValue s=outerSum initial i

structure Inner (initial : MachineState) (i j : ℕ) (s : MachineState) : Prop
    extends Stable initial s where
  row_counter : s.indices 118023=i
  counter : s.indices 118024=j
  matrix_pointer : s.indices 118020=initial.indices 118000+2*(i*order initial+j)
  column_pointer : s.indices 118021=initial.indices 118001+2*(i+1)
  row_pointer : s.indices 118022=initial.indices 118002+2*j
  column_value : columnValue s=readComplex initial.memory (initial.indices 118001) i
  outer_value : outerValue s=outerSum initial i
  inner_value : innerValue s=innerSum initial i j

theorem prepared_outer (initial : MachineState) : Outer initial 0 (prepared initial) := by
  refine ⟨prepared_stable initial,?_,?_,?_,?_⟩
  · simp [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates]
  · simp [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates]
  · simp [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates]
  · apply Complex.ext <;> simp [prepared,sumPrepared,snapshot,updates,outerValue,outerSum]

theorem Inner.pc_transfer {initial s : MachineState} {i j : ℕ} (h : Inner initial i j s) (pc : ℕ) :
    Inner initial i j {s with pc:=pc} :=
  ⟨h.toStable.pc_transfer pc,h.row_counter,h.counter,h.matrix_pointer,h.column_pointer,
   h.row_pointer,h.column_value,h.outer_value,h.inner_value⟩

theorem Outer.row_started {initial s : MachineState} {i : ℕ} (h : Outer initial i s) :
    Inner initial i 0 (rowStarted s) := by
  have hv : s.indices 118002=initial.indices 118002 := h.indices 118002 (by decide)
  refine ⟨h.toStable.row_started,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [rowStarted,snapshot,updates] using h.counter
  · simp [rowStarted,snapshot,updates]
  · simpa [rowStarted,snapshot,updates] using h.matrix_pointer
  · simp [rowStarted,snapshot,updates,h.column_pointer]
    ring
  · simp [rowStarted,snapshot,updates,hv]
  · rw [row_started_column,h.memory,h.column_pointer,word_offset]
  · rw [row_started_outer];exact h.value
  · rw [row_started_inner,innerSum_zero]

theorem Inner.next {initial s : MachineState} {i j : ℕ} (h : Inner initial i j s) :
    Inner initial i (j+1) (innerNext s) := by
  refine ⟨h.toStable.inner_next,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.row_counter
  · simp [innerNext,innerRead,innerArithmetic,snapshot,updates,h.counter]
  · simp [innerNext,innerRead,innerArithmetic,snapshot,updates,h.matrix_pointer]
    ring
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.column_pointer
  · simp [innerNext,innerRead,innerArithmetic,snapshot,updates,h.row_pointer]
    ring
  · rw [inner_next_column];exact h.column_value
  · rw [inner_next_outer];exact h.outer_value
  · rw [inner_next_value,h.inner_value,h.memory,h.matrix_pointer,h.row_pointer,word_offset,word_offset]
    exact (innerSum_succ initial i j).symm

theorem Inner.row_next {initial s : MachineState} {i : ℕ}
    (h : Inner initial i (order initial) s) : Outer initial (i+1) (rowNext s) := by
  refine ⟨h.toStable.row_next,?_,?_,?_,?_⟩
  · simp [rowNext,snapshot,updates,h.row_counter]
  · simp [rowNext,snapshot,updates,h.matrix_pointer]
    ring
  · simpa [rowNext,snapshot,updates] using h.column_pointer
  · rw [row_next_value,h.outer_value,h.column_value,h.inner_value]
    exact (outerSum_succ initial i).symm

end NLARootDirectPenaltyCoefficient
end
