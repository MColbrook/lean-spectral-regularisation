module

public import SpectralRegularisation.Implementation.VectorSquaredSumProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorSquaredSumData
open DeterministicSpectralRegularisation NLAVectorSquaredSumProgram

structure Inputs (count source stride : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 59000=count
  source_eq : s.indices 59001=source
  stride_eq : s.indices 59002=stride

structure Invariant (count source stride j : ℕ) (initial state : MachineState) : Prop
    extends Inputs count source stride state where
  pc : state.pc=6
  counter : state.indices 59100=j
  one : state.indices 59103=1
  step : state.indices 59102=2*stride
  address : state.indices 59101=source+2*stride*j
  sum : state.registers 64=value j stride source initial.memory
  memory : state.memory=initial.memory
  indices : ∀i,(i<59100 ∨ 59106 ≤ i) → state.indices i=initial.indices i
  reals : ∀i,(i<64 ∨ 67 ≤ i) → state.registers i=initial.registers i

theorem value_zero (stride source : ℕ) (memory : ℕ→ℝ) : value 0 stride source memory=0 := by
  simp [value]

theorem value_succ (j stride source : ℕ) (memory : ℕ→ℝ) :
    value (j+1) stride source memory=value j stride source memory+
      (memory (source+2*stride*j)^2+memory (source+2*stride*j+1)^2) := by
  simp only [value,Finset.sum_range_succ]

theorem value_nonnegative (j stride source : ℕ) (memory : ℕ→ℝ) : 0 ≤ value j stride source memory := by
  exact Finset.sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))

end NLAVectorSquaredSumData
