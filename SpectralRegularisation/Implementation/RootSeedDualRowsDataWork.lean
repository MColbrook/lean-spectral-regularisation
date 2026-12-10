module

public import SpectralRegularisation.Implementation.RootSeedDualRowsStateWork
public import SpectralRegularisation.Implementation.VectorNormalizationAlgebraWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramControlWork

@[expose] public section

/-! Fixed input registers and memory facts for actual row-norm division. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLARootSeedDualRowsProgram NLARootSeedDualRowsState

def fixedIndices : List ℕ := [94620,94621,94622,94607,94690,94691]

structure Fixed (n source destination : ℕ) (s : MachineState) : Prop where
  count : s.indices 94620 = n
  sourceWord : s.indices 94621 = source
  destinationWord : s.indices 94622 = destination
  stride : s.indices 94607 = 2*n
  zero : s.indices 94690 = 0
  one : s.indices 94691 = 1

theorem Fixed.transfer {n source destination : ℕ} {s t : MachineState}
    (h : Fixed n source destination s) (hi : ∀ i,i ∈ fixedIndices → t.indices i = s.indices i) :
    Fixed n source destination t := by
  constructor
  · rw [hi 94620 (by simp [fixedIndices])];exact h.count
  · rw [hi 94621 (by simp [fixedIndices])];exact h.sourceWord
  · rw [hi 94622 (by simp [fixedIndices])];exact h.destinationWord
  · rw [hi 94607 (by simp [fixedIndices])];exact h.stride
  · rw [hi 94690 (by simp [fixedIndices])];exact h.zero
  · rw [hi 94691 (by simp [fixedIndices])];exact h.one

theorem Fixed.pc_transfer {n source destination : ℕ} {s : MachineState}
    (h : Fixed n source destination s) (pc : ℕ) : Fixed n source destination {s with pc:=pc} :=
  h.transfer (fun _ _ => rfl)

theorem initial_fixed (n source destination : ℕ) (s : MachineState)
    (hn : s.indices 94620 = n) (hs : s.indices 94621 = source) (hd : s.indices 94622 = destination) :
    Fixed n source destination (run initialAssignments s) := by
  rcases initial_values s with ⟨hz,h1,h2,hj,hst,hn',hs',hd'⟩
  exact ⟨hn'.trans hn,hs'.trans hs,hd'.trans hd,by simpa [hn] using hst,hz,h1⟩

theorem setup_fixed (n source destination : ℕ) (s : MachineState) (h : Fixed n source destination s) :
    Fixed n source destination (sumState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi <;> subst i <;> simp [sumState]

theorem scale_fixed (n source destination : ℕ) (s : MachineState) (h : Fixed n source destination s) :
    Fixed n source destination (scaleState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi <;> subst i <;> simp [scaleState]

theorem advance_fixed (n source destination : ℕ) (s : MachineState) (h : Fixed n source destination s) :
    Fixed n source destination (advanceState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi <;> subst i <;> simp [advanceState]

theorem fixed_index_large (i : ℕ) (hi : i ∈ fixedIndices) : 90000 ≤ i := by
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi <;> omega

theorem sum_inputs (n source destination j : ℕ) (s : MachineState)
    (h : Fixed n source destination s) (hj : s.indices 94603 = j) :
    NLAVectorSquaredSumData.Inputs n (source+2*n*j) 1 (sumState s) := by
  constructor <;> simp [sumState,h.count,h.sourceWord,hj,h.stride,h.zero,Nat.mul_comm,Nat.mul_left_comm]

theorem sum_destination (n source destination j : ℕ) (s : MachineState)
    (h : Fixed n source destination s) (hj : s.indices 94603 = j) :
    (sumState s).indices 94605 = destination+2*n*j := by
  simp [sumState,h.destinationWord,hj,h.stride,Nat.mul_comm,Nat.mul_left_comm]

theorem row_word_shift (memory : ℕ → ℝ) (base n j i : ℕ) :
    readComplex memory (base+2*n*j) i = readComplex memory base (n*j+i) := by
  apply Complex.ext <;> simp only [readComplex]
  all_goals congr 1 <;> ring

theorem value_prefix_congr (n source frontier : ℕ) (j : Fin n) (a b : ℕ → ℝ)
    (hSpan : source+2*(n*n) ≤ frontier) (h : ∀ x,x < frontier → a x=b x) :
    NLAVectorSquaredSumProgram.value n 1 (source+2*n*j.val) a =
      NLAVectorSquaredSumProgram.value n 1 (source+2*n*j.val) b := by
  apply NLAVectorNormalizationAlgebra.value_congr
  intro i hi
  have hb := NLARootSeedPhysicalGramControl.output_row_before_reference n source j.val j.is_lt
  rw [show 1*i=i by omega]
  simp only [readComplex,h _ (by omega : source+2*n*j.val+2*i < frontier),
    h _ (by omega : source+2*n*j.val+2*i+1 < frontier)]

end NLARootSeedDualRowsData
end
