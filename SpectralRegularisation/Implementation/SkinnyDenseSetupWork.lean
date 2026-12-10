module

public import SpectralRegularisation.Implementation.SkinnyDenseProgramWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseSetup
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLARectangularTileGeometry NLASkinnyDenseProgram

theorem Inputs.transfer (n w a b output : ℕ) {s t : MachineState} (h : Inputs n w a b output s)
    (hi : ∀ i, 1700 ≤ i → i < 1705 → t.indices i = s.indices i) : Inputs n w a b output t :=
  ⟨(hi 1700 (by decide) (by decide)).trans h.n_eq,
   (hi 1701 (by decide) (by decide)).trans h.w_eq,
   (hi 1702 (by decide) (by decide)).trans h.left_eq,
   (hi 1703 (by decide) (by decide)).trans h.right_eq,
   (hi 1704 (by decide) (by decide)).trans h.output_eq⟩

theorem Caches.transfer (n w a b output : ℕ) {s t : MachineState} (h : Caches n w a b output s)
    (hi : ∀ i, 1700 ≤ i → i ≤ 1710 → t.indices i = s.indices i) : Caches n w a b output t :=
  ⟨Inputs.transfer n w a b output h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
   (hi 1705 (by decide) (by decide)).trans h.fresh_eq,
   (hi 1706 (by decide) (by decide)).trans h.right_base,
   (hi 1707 (by decide) (by decide)).trans h.product_base,
   (hi 1710 (by decide) (by decide)).trans h.zero⟩

theorem assignment_trace (args : List Assignment) (s : MachineState) :
    ChainExecution [program args] s (args.length+1) (run args {s with pc := 0}) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  simpa only [Nat.add_zero] using
    ChainExecution.cons (program args) [] s (run args {s with pc := 0})
      (run args {s with pc := 0}) args.length 0 he hh (ChainExecution.nil _)

theorem allocation_trace (n w a b output : ℕ) (s : MachineState) (h : Inputs n w a b output s) :
    ∃ final, ChainExecution [program allocationArguments] s 14 final ∧
      Caches n w a b output final ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  refine ⟨final,assignment_trace allocationArguments s,?_,run_memory _ _,run_reals _ _,?_⟩
  · constructor
    · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,h.n_eq,h.w_eq,h.left_eq,h.right_eq,h.output_eq]
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,h.n_eq,h.w_eq,
      h.left_eq,h.right_eq,h.output_eq,freshBase,rightBase,productBase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · intro i hi
    apply run_index_outside
    simp [allocationArguments,destination]
    omega

theorem fresh_covers (n w a b output : ℕ) :
    a+2*n*n ≤ freshBase n w a b output ∧ b+2*w*n ≤ freshBase n w a b output ∧
      output+2*w*n ≤ freshBase n w a b output := by
  unfold freshBase
  constructor
  · omega
  · constructor <;> nlinarith

theorem ordered_arrays (n w a b output : ℕ) :
    freshBase n w a b output+2*n*n = rightBase n w a b output ∧
      rightBase n w a b output+2*n*w = productBase n w a b output := ⟨rfl,rfl⟩

theorem readRect_cell (memory : ℕ → ℝ) (base rows cols : ℕ) (i : Fin rows) (j : Fin cols) :
    readRect memory base rows cols i j = readCell memory base cols i.val j.val := by
  simp [readRect,readCell,NLARectangularTileGeometry.address,Nat.mul_comm]

theorem readRect_low_frame (before after : ℕ → ℝ) (base rows cols stop : ℕ)
    (hEnd : base+2*rows*cols ≤ stop) (hLow : ∀ x, x < stop → after x = before x) :
    readRect after base rows cols = readRect before base rows cols := by
  ext i j
  rw [readRect_cell,readRect_cell]
  exact NLAThinTileProduct.readCell_low_frame before after base rows cols stop hEnd hLow i j

theorem readDense_eq_readRect (memory : ℕ → ℝ) (base n : ℕ) :
    NLADenseSkinnyTileInputs.readDense memory base n = readRect memory base n n := by
  ext i j
  rw [NLADenseSkinnyTileInputs.readDense,NLARectangularConjugateTranspose.readMatrix_cell,readRect_cell]

theorem readSkinny_eq_readRect (memory : ℕ → ℝ) (base n w : ℕ) :
    NLADenseSkinnyTileInputs.readSkinny memory base n w = readRect memory base n w := by
  ext i j
  rw [readRect_cell]
  rfl

end NLASkinnyDenseSetup
