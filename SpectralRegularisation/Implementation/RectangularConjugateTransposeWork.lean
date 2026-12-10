module

public import SpectralRegularisation.Implementation.RectangularCropRootWork
public import SpectralRegularisation.Implementation.ThinTileGathersWork
public import SpectralRegularisation.Implementation.MatrixConjugateTransposeWork

@[expose] public section

noncomputable section
namespace NLARectangularConjugateTranspose
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAPaddedRectangularGather
open NLARectangularCropRoot
open scoped ComplexConjugate

/-! This backend deliberately uses square zero-padding, square conjugate
transpose, and a charged rectangular row crop. Its honest overhead is
quadratic in rows+columns, rather than linear in the rectangular word count. -/

def side (rows cols : ℕ) : ℕ := rows+cols
def freshBase (rows cols source output : ℕ) : ℕ := source+output+2*rows*cols
def transposeBase (rows cols source output : ℕ) : ℕ :=
  freshBase rows cols source output+2*(side rows cols)*(side rows cols)
def workspaceEnd (rows cols source output : ℕ) : ℕ :=
  transposeBase rows cols source output+2*(side rows cols)*(side rows cols)

def gatherArguments : List Assignment := [
  .literal 1510 0,.literal 1511 2,.add 1504 1500 1501,
  .mul 1505 1500 1501,.mul 1505 1505 1511,
  .add 1505 1505 1502,.add 1505 1505 1503,
  .mul 1506 1504 1504,.mul 1506 1506 1511,.add 1506 1505 1506,
  .add 0 1504 1510,.add 15 1502 1510,.add 16 1505 1510,
  .add 20 1500 1510,.add 21 1501 1510,.literal 22 0,.literal 23 0,
  .add 24 1504 1510,.add 25 1504 1510,.literal 26 0,.literal 27 0]

def transposeArguments : List Assignment := [
  .add 0 1504 1510,.add 16 1505 1510,.add 17 1506 1510]

def cropArguments : List Assignment := [
  .add 1400 1501 1510,.add 1401 1500 1510,.add 1402 1504 1510,
  .add 1403 1506 1510,.add 1404 1503 1510]

def sources : List Program := [program gatherArguments,NLARectangularTileMachine.tileProgram,
  program transposeArguments,NLAMatrixConjugateTranspose.transposeProgram,
  program cropArguments,NLARectangularCropRows.cropProgram]

def transposeProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

structure Inputs (rows cols source output : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 1500 = rows
  cols_eq : s.indices 1501 = cols
  source_eq : s.indices 1502 = source
  output_eq : s.indices 1503 = output

structure Caches (rows cols source output : ℕ) (s : MachineState) : Prop extends Inputs rows cols source output s where
  side_eq : s.indices 1504 = side rows cols
  fresh_eq : s.indices 1505 = freshBase rows cols source output
  transpose_eq : s.indices 1506 = transposeBase rows cols source output
  zero : s.indices 1510 = 0

theorem Inputs.transfer (rows cols source output : ℕ) {s t : MachineState}
    (h : Inputs rows cols source output s)
    (hi : ∀ i, 1500 ≤ i → i < 1504 → t.indices i = s.indices i) : Inputs rows cols source output t :=
  ⟨(hi 1500 (by decide) (by decide)).trans h.rows_eq,
   (hi 1501 (by decide) (by decide)).trans h.cols_eq,
   (hi 1502 (by decide) (by decide)).trans h.source_eq,
   (hi 1503 (by decide) (by decide)).trans h.output_eq⟩

theorem Caches.transfer (rows cols source output : ℕ) {s t : MachineState}
    (h : Caches rows cols source output s)
    (hi : ∀ i, 1500 ≤ i → i ≤ 1510 → t.indices i = s.indices i) : Caches rows cols source output t := by
  refine ⟨Inputs.transfer rows cols source output h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
    (hi 1504 (by decide) (by decide)).trans h.side_eq,
    (hi 1505 (by decide) (by decide)).trans h.fresh_eq,
    (hi 1506 (by decide) (by decide)).trans h.transpose_eq,
    (hi 1510 (by decide) (by decide)).trans h.zero⟩

theorem fresh_covers (rows cols source output : ℕ) :
    source+2*rows*cols ≤ freshBase rows cols source output ∧
      output+2*rows*cols ≤ freshBase rows cols source output := by
  unfold freshBase
  omega

theorem readMatrix_cell (memory : ℕ → ℝ) (base n : ℕ) (i j : Fin n) :
    readMatrix memory base n i j = readCell memory base n i.val j.val := by
  simp [readMatrix,NLAMatrixBlockGather.complexWord,readCell,NLARectangularTileGeometry.address,Nat.mul_comm]

theorem gather_trace (rows cols source output : ℕ) (s : MachineState)
    (h : Inputs rows cols source output s) :
    ∃ ticks final, ChainExecution [program gatherArguments,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*(side rows cols)*(side rows cols)+27 ∧
      readMatrix final.memory (freshBase rows cols source output) (side rows cols) =
        (fun i j => if i.val < rows ∧ j.val < cols then readCell s.memory source cols i.val j.val else 0) ∧
      Caches rows cols source output final ∧
      (∀ x, x < freshBase rows cols source output ∨
        freshBase rows cols source output+2*(side rows cols)*(side rows cols) ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  let args := run gatherArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct gatherArguments {s with pc := 0} rfl
  have hCaches : Caches rows cols source output args := by
    constructor
    · constructor <;> simp [args,gatherArguments,run,applyAssignment,value,destination,h.rows_eq,h.cols_eq,h.source_eq,h.output_eq]
    all_goals simp [args,gatherArguments,run,applyAssignment,value,destination,
      h.rows_eq,h.cols_eq,h.source_eq,h.output_eq,side,freshBase,transposeBase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  have hArgs : args.indices 0 = side rows cols ∧ args.indices 15 = source ∧
      args.indices 16 = freshBase rows cols source output ∧ args.indices 20 = rows ∧
      args.indices 21 = cols ∧ args.indices 22 = 0 ∧ args.indices 23 = 0 ∧ GatherLayout (side rows cols) args := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
      simp [args,gatherArguments,run,applyAssignment,value,destination,
        h.rows_eq,h.cols_eq,h.source_eq,h.output_eq,side,freshBase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  have hArgIndex (i : ℕ) (hi : 1530 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [gatherArguments,destination]
    omega
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  obtain ⟨t,final,he,hh,hp,ht,hValues,hm,hi,hr⟩ :=
    padded_gather_correct (side rows cols) {args with pc := 0} rfl hArgs.1
      ⟨hArgs.2.2.2.2.2.2.2.rows,hArgs.2.2.2.2.2.2.2.columns,
        hArgs.2.2.2.2.2.2.2.rowOrigin,hArgs.2.2.2.2.2.2.2.columnOrigin⟩
      (Or.inl (by simpa only [hArgs.2.1,hArgs.2.2.1,hArgs.2.2.2.1,hArgs.2.2.2.2.1] using (fresh_covers rows cols source output).1))
  have tailTrace := ChainExecution.cons NLARectangularTileMachine.tileProgram [] args final final t 0 he hh (ChainExecution.nil final)
  refine ⟨21+1+(t+1+0),final,
    ChainExecution.cons (program gatherArguments) _ s args final 21 _ heArgs hhArgs tailTrace,
    by omega,?_,Caches.transfer rows cols source output hCaches (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · ext i j
    rw [readMatrix_cell]
    have hx := hValues i.val i.isLt j.val j.isLt
    simpa [paddedCell,hArgs.2.1,hArgs.2.2.1,hArgs.2.2.2.1,hArgs.2.2.2.2.1,
      hArgs.2.2.2.2.2.1,hArgs.2.2.2.2.2.2.1,hmArgs] using hx
  · intro x hx
    have hx' : x < args.indices 16 ∨ args.indices 16+2*(side rows cols)*(side rows cols) ≤ x := by rwa [hArgs.2.2.1]
    exact (hm x hx').trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgIndex i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLARectangularConjugateTranspose

