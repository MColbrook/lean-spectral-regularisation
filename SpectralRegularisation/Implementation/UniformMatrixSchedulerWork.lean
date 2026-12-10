module

public import SpectralRegularisation.Implementation.NaturalStackFramesWork
public import SpectralRegularisation.Implementation.NaturalFrameMarshallingWork
public import SpectralRegularisation.Implementation.FixedRankMatrixRecursionWork
public import SpectralRegularisation.Implementation.MatrixBlockGatherWork
public import SpectralRegularisation.Implementation.RealWeightedBlockAxpyWork
public import SpectralRegularisation.Implementation.MemoryZeroWork
public import SpectralRegularisation.Implementation.ComplexScalarProductWork
public import SpectralRegularisation.Implementation.RationalConstantTableWork
public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

noncomputable section

namespace NLAUniformMatrixScheduler

open DeterministicSpectralRegularisation NLAFixedRankMatrix
open scoped BigOperators

/-!
Depth-first scheduler for one fixed rank decomposition.

Canonical local arrays, measured in real words, are A at base, B at base+2n²,
C at base+4n² and one gather temporary at base+6n². Child arena starts at
base+8n², while the recursive arena fits in16n² for child order m with2m≤n.
The parent(n,rank,m) metadata in indices64..66 is serialized with fixed F=3;
arena base1001 and absolute stack cursor1000 stay in protected Nat registers.
After pop, parent base is recovered by actual subtraction of8*parent_n² from
the child base. Saved fields are local dimensions and a fixed-rank stage, not
global address offsets. Thus the coarse decoder bound can be absorbed in the
current n² overhead without hiding a global-root logarithmic factor.

One shared rank-loop callsite zeroes child A/B, forms them by ordinary reads
from a fixed rational coefficient table and actual gather/AXPY kernels, pushes
metadata and enters the SAME core entry label on child n/q. The shared pure
Nat repeated-subtraction quotient kernel provides the child order with
linear charged work and no division/conversion oracle. One child result is
materialized and then accumulated into all q² parent output blocks. Every
child returns to one fixed label; the saved rank is data, not a return PC.
There is no indirect PC or recursive-call opcode. A normal copy-to-self
instruction implements each charged fixed jump.
-/

/-- An ordinary charged field-register copy implements a fixed identity jump. -/
theorem copy_self_execute (p : Program) (s : MachineState) (nextPC : ℕ)
    (hFetch : p[s.pc]? = some (.copy 0 0 nextPC)) :
    execute p 1 s = some {s with pc := nextPC} := by
  have hUpdate : Function.update s.registers 0 (s.registers 0) = s.registers := by
    funext i
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi]
  simp [execute, step, hFetch, hUpdate]

/-- This composition consumes the replacement stop and charges its one actual
copy instruction. Its source-trace premise is instantiated by checked kernels. -/
theorem embedded_kernel_then_jump (before source after : Program) (nextPC t : ℕ)
    (initial final : MachineState) (he : execute source t initial = some final)
    (hh : Halted source final) :
    execute (embedProgram before source after (.copy 0 0 nextPC)) (t + 1)
        (relocateState before.length initial) =
      some {(relocateState before.length final) with pc := nextPC} := by
  have hKernel := embedProgram_execute before source after (.copy 0 0 nextPC) t initial final he
  rw [execute_add, hKernel, Option.bind_some]
  exact copy_self_execute _ _ _ (embedProgram_halt_target before source after (.copy 0 0 nextPC) final hh)

def aBase (base : ℕ) : ℕ := base
def bBase (base n : ℕ) : ℕ := base + 2 * n * n
def cBase (base n : ℕ) : ℕ := base + 4 * n * n
def tempBase (base n : ℕ) : ℕ := base + 6 * n * n
def childBase (base n : ℕ) : ℕ := base + 8 * n * n
def arenaEnd (base n : ℕ) : ℕ := base + 16 * n * n

theorem temporary_before_child (base n m : ℕ) (h : m ≤ n) :
    tempBase base n + 2 * m * m ≤ childBase base n := by
  have hSquare := Nat.mul_self_le_mul_self h
  simp only [tempBase, childBase]
  nlinarith

theorem child_arena_inside (base n m : ℕ) (h : 2 * m ≤ n) :
    arenaEnd (childBase base n) m ≤ arenaEnd base n := by
  have hSquare := Nat.mul_self_le_mul_self h
  simp only [arenaEnd, childBase]
  nlinarith

theorem child_order_le (q n m : ℕ) (hq : 2 ≤ q) (hOrder : n = q * m) : 2 * m ≤ n := by
  rw [hOrder]
  exact Nat.mul_le_mul_right m hq

namespace Registers
def activeBase : ℕ := 1001
def zero : ℕ := 1011
def two : ℕ := 1012
def four : ℕ := 1013
end Registers

def leafPrepare (start : ℕ) : Program := [
  .indexAdd 16 Registers.activeBase Registers.zero (start + 1),
  .indexAdd 17 Registers.activeBase Registers.two (start + 2),
  .indexAdd 18 Registers.activeBase Registers.four (start + 3)]

def leafReady (s : MachineState) (base : ℕ) : MachineState :=
  {s with
    pc := s.pc + 3
    indices := Function.update (Function.update (Function.update s.indices 16 base) 17 (base + 2)) 18 (base + 4)}

theorem leafPrepare_execute (p : Program) (s : MachineState) (base : ℕ)
    (hBase : s.indices Registers.activeBase = base) (hZero : s.indices Registers.zero = 0)
    (hTwo : s.indices Registers.two = 2) (hFour : s.indices Registers.four = 4)
    (h0 : p[s.pc]? = some (.indexAdd 16 Registers.activeBase Registers.zero (s.pc + 1)))
    (h1 : p[s.pc + 1]? = some (.indexAdd 17 Registers.activeBase Registers.two (s.pc + 2)))
    (h2 : p[s.pc + 2]? = some (.indexAdd 18 Registers.activeBase Registers.four (s.pc + 3))) :
    execute p 3 s = some (leafReady s base) := by
  simp only [Registers.activeBase, Registers.zero, Registers.two, Registers.four] at hBase hZero hTwo hFour h0 h1 h2
  simp [execute, step, h0, h1, h2, hBase, hZero, hTwo, hFour, leafReady,
    Registers.activeBase, Registers.zero, Registers.two, Registers.four]

/-- nextPC is a fixed compiled label, not a runtime indirect address. -/
def leafCode (start nextPC : ℕ) : Program := leafPrepare start ++
  NLAComplexScalarProduct.scalarProductProgram.map (relocateInstruction (start + 3) (.copy 0 0 nextPC))

theorem leafCode_length (start nextPC : ℕ) : (leafCode start nextPC).length = 20 := by
  simp [leafCode, leafPrepare, NLAComplexScalarProduct.scalarProductProgram_length]

/-- The actual constant-size scalar leaf, including all address preparation
and the consumed one-step copy-self return to a fixed controller label. -/
theorem leaf_stage (before after : Program) (nextPC base : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hBase : s.indices Registers.activeBase = base)
    (hZero : s.indices Registers.zero = 0) (hTwo : s.indices Registers.two = 2)
    (hFour : s.indices Registers.four = 4) :
    ∃ final, execute (before ++ leafCode before.length nextPC ++ after) 20 s = some final ∧
      final.pc = nextPC ∧ NLAComplexScalarProduct.complexWord final.memory (base + 4) =
        NLAComplexScalarProduct.complexWord s.memory base * NLAComplexScalarProduct.complexWord s.memory (base + 2) ∧
      (∀ a, a ≠ base + 4 → a ≠ base + 5 → final.memory a = s.memory a) ∧
      (∀ i, 19 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = s.registers i) := by
  let p := before ++ leafCode before.length nextPC ++ after
  have h0 : p[s.pc]? = some (.indexAdd 16 Registers.activeBase Registers.zero (s.pc + 1)) := by
    rw [hpc]
    simpa [p, leafCode, leafPrepare, List.append_assoc] using instruction_at_prefix before
      ([.indexAdd 17 Registers.activeBase Registers.two (before.length + 2),
        .indexAdd 18 Registers.activeBase Registers.four (before.length + 3)] ++
        NLAComplexScalarProduct.scalarProductProgram.map (relocateInstruction (before.length + 3) (.copy 0 0 nextPC)) ++ after)
      (.indexAdd 16 Registers.activeBase Registers.zero (before.length + 1))
  have h1 : p[s.pc + 1]? = some (.indexAdd 17 Registers.activeBase Registers.two (s.pc + 2)) := by
    rw [hpc]
    simpa [p, leafCode, leafPrepare, List.append_assoc] using instruction_at_prefix
      (before ++ [.indexAdd 16 Registers.activeBase Registers.zero (before.length + 1)])
      ([.indexAdd 18 Registers.activeBase Registers.four (before.length + 3)] ++
        NLAComplexScalarProduct.scalarProductProgram.map (relocateInstruction (before.length + 3) (.copy 0 0 nextPC)) ++ after)
      (.indexAdd 17 Registers.activeBase Registers.two (before.length + 2))
  have h2 : p[s.pc + 2]? = some (.indexAdd 18 Registers.activeBase Registers.four (s.pc + 3)) := by
    rw [hpc]
    simpa [p, leafCode, leafPrepare, List.append_assoc] using instruction_at_prefix
      (before ++ [.indexAdd 16 Registers.activeBase Registers.zero (before.length + 1),
        .indexAdd 17 Registers.activeBase Registers.two (before.length + 2)])
      (NLAComplexScalarProduct.scalarProductProgram.map (relocateInstruction (before.length + 3) (.copy 0 0 nextPC)) ++ after)
      (.indexAdd 18 Registers.activeBase Registers.four (before.length + 3))
  have hSetup := leafPrepare_execute p s base hBase hZero hTwo hFour h0 h1 h2
  let ready := leafReady s base
  let beforeKernel := before ++ leafPrepare before.length
  have hReadyPC : ready.pc = beforeKernel.length := by simp [ready, leafReady, hpc, beforeKernel, leafPrepare]
  obtain ⟨out, he, hAt, hp, hz, hm, hi, hr⟩ := NLAComplexScalarProduct.scalarProductProgram_in_caller
    beforeKernel after (.copy 0 0 nextPC) ready hReadyPC
  have hProgram : p = embedProgram beforeKernel NLAComplexScalarProduct.scalarProductProgram after (.copy 0 0 nextPC) := by
    simp [p, leafCode, beforeKernel, leafPrepare, embedProgram, List.append_assoc]
  rw [← hProgram] at he hAt
  have hJump := copy_self_execute p out nextPC hAt
  refine ⟨{out with pc := nextPC}, ?_, rfl, ?_, ?_, ?_, hr⟩
  · change execute p 20 s = _
    rw [show 20 = 3 + (16 + 1) by decide, execute_add, hSetup, Option.bind_some,
      execute_add, he, Option.bind_some]
    exact hJump
  · simpa [ready, leafReady] using hz
  · intro a hA hB
    exact hm a (by simpa [ready, leafReady] using hA) (by simpa [ready, leafReady, Nat.add_assoc] using hB)
  · intro i hI
    change out.indices i = s.indices i
    rw [hi i (by omega) (by omega)]
    simp [ready, leafReady, Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 18)]

/-- A finite code fragment whose length is independent of compiled labels.
Fragments carry no runtime/correctness oracle. Concrete stage builders must
instantiate code and the length identity with actual instructions. -/
structure Fragment where
  size : ℕ
  code : (ℕ → ℕ) → ℕ → Program
  code_length : ∀ labels start, (code labels start).length = size

def fragmentOffset (parts : List Fragment) (j : ℕ) : ℕ := ((parts.take j).map Fragment.size).sum

def assembleAt (labels : ℕ → ℕ) : ℕ → List Fragment → Program
  | _, [] => []
  | start, part :: rest => part.code labels start ++ assembleAt labels (start + part.size) rest

def assemble (parts : List Fragment) : Program := assembleAt (fragmentOffset parts) 0 parts

theorem assembleAt_length (labels : ℕ → ℕ) (start : ℕ) (parts : List Fragment) :
    (assembleAt labels start parts).length = (parts.map Fragment.size).sum := by
  induction parts generalizing start with
  | nil => rfl
  | cons part rest ih => simp [assembleAt, part.code_length, ih]

theorem fragmentOffset_cons (part : Fragment) (rest : List Fragment) (j : ℕ) :
    fragmentOffset (part :: rest) (j + 1) = part.size + fragmentOffset rest j := by
  simp [fragmentOffset]

theorem assembleAt_fragment (labels : ℕ → ℕ) (start : ℕ) (parts : List Fragment) (j : ℕ)
    (hj : j < parts.length) :
    ∃ before after, assembleAt labels start parts =
        before ++ (parts[j]).code labels (start + fragmentOffset parts j) ++ after ∧
      before.length = fragmentOffset parts j := by
  induction parts generalizing start j with
  | nil => simp at hj
  | cons part rest ih =>
    cases j with
    | zero =>
      refine ⟨[], assembleAt labels (start + part.size) rest, ?_, ?_⟩ <;>
        simp [assembleAt, fragmentOffset]
    | succ j =>
      obtain ⟨before, after, he, hLen⟩ := ih (start + part.size) j (by simpa using hj)
      refine ⟨part.code labels start ++ before, after, ?_, ?_⟩
      · simp only [assembleAt]
        rw [he]
        simp [fragmentOffset_cons, Nat.add_assoc, List.append_assoc]
      · rw [List.length_append, part.code_length, hLen, fragmentOffset_cons]

theorem assemble_fragment (parts : List Fragment) (j : ℕ) (hj : j < parts.length) :
    ∃ before after, assemble parts =
        before ++ (parts[j]).code (fragmentOffset parts) (fragmentOffset parts j) ++ after ∧
      before.length = fragmentOffset parts j := by
  simpa [assemble] using assembleAt_fragment (fragmentOffset parts) 0 parts j hj

def kernelFragment (source : Program) (target : ℕ) : Fragment where
  size := source.length
  code := fun labels start => source.map (relocateInstruction start (.copy 0 0 (labels target)))
  code_length := by intro labels start; simp

/-- Physical fragment placement plus a verified kernel trace yields an actual
assembled-program trace, with the ordinary copy-self stop also charged. -/
theorem assembled_kernel_execute (parts : List Fragment) (j target t : ℕ) (hj : j < parts.length)
    (source : Program) (hPart : parts[j] = kernelFragment source target)
    (initial final : MachineState) (he : execute source t initial = some final) (hh : Halted source final) :
    execute (assemble parts) (t + 1) (relocateState (fragmentOffset parts j) initial) =
      some {(relocateState (fragmentOffset parts j) final) with pc := fragmentOffset parts target} := by
  obtain ⟨before, after, hp, hLen⟩ := assemble_fragment parts j hj
  rw [hPart] at hp
  have hProgram : assemble parts = embedProgram before source after
      (.copy 0 0 (fragmentOffset parts target)) := by
    rw [hp]
    simp only [kernelFragment, embedProgram, hLen]
  rw [hProgram, ← hLen]
  exact embedded_kernel_then_jump before source after (fragmentOffset parts target) t initial final he hh

/-- Static row-major indexing of the fixed rational coefficient block. The
inverse equivalence is used only while building finite program literals. -/
def coefficientIndex (R q : ℕ) : Fin R × (Fin q × Fin q) ≃ Fin (R * q * q) :=
  (Equiv.prodCongr (Equiv.refl (Fin R))
    (finProdFinEquiv : Fin q × Fin q ≃ Fin (q * q))).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_assoc R q q).symm))

theorem coefficientIndex_val (R q : ℕ) (r : Fin R) (i j : Fin q) :
    (coefficientIndex R q (r, (i, j))).val = r.val * q * q + i.val * q + j.val := by
  change (j.val + q * i.val) + (q * q) * r.val = _
  ring

def coefficientBlock {R q : ℕ} (f : Fin R → Fin q → Fin q → ℚ) : List ℚ :=
  List.ofFn (fun idx : Fin (R * q * q) =>
    let p := (coefficientIndex R q).symm idx
    f p.1 p.2.1 p.2.2)

theorem coefficientBlock_length {R q : ℕ} (f : Fin R → Fin q → Fin q → ℚ) :
    (coefficientBlock f).length = R * q * q := by simp [coefficientBlock]

theorem coefficientBlock_value {R q : ℕ} (f : Fin R → Fin q → Fin q → ℚ)
    (r : Fin R) (i j : Fin q) :
    (coefficientBlock f).getD (r.val * q * q + i.val * q + j.val) 0 = f r i j := by
  let idx := coefficientIndex R q (r, (i, j))
  have hGet : (coefficientBlock f).getD idx.val 0 =
      f ((coefficientIndex R q).symm idx).1 ((coefficientIndex R q).symm idx).2.1
        ((coefficientIndex R q).symm idx).2.2 := by
    simp [coefficientBlock, List.getD, idx.isLt]
  have hInverse : (coefficientIndex R q).symm idx = (r, (i, j)) :=
    (coefficientIndex R q).symm_apply_apply _
  rw [hInverse, coefficientIndex_val] at hGet
  exact hGet

def coefficientValues {q R : ℕ} (s : Scheme q R) : List ℚ :=
  coefficientBlock s.a ++ coefficientBlock s.b ++ coefficientBlock s.c

theorem coefficientValues_length {q R : ℕ} (s : Scheme q R) :
    (coefficientValues s).length = 3 * (R * q * q) := by
  simp [coefficientValues, coefficientBlock_length]
  omega

/-- This program is fixed by the rational scheme, with no matrix dimension
argument and no assumed coefficient table in memory. -/
def coefficientProgram {q R : ℕ} (s : Scheme q R) : Program :=
  NLARationalConstantTable.constantProgram (coefficientValues s)

theorem coefficientProgram_length {q R : ℕ} (s : Scheme q R) :
    (coefficientProgram s).length = 9 * (R * q * q) + 2 := by
  simp [coefficientProgram, NLARationalConstantTable.constantProgram_length, coefficientValues_length]
  omega

theorem coefficientRow_lt (R q : ℕ) (r : Fin R) (i j : Fin q) :
    r.val * q * q + i.val * q + j.val < R * q * q := by
  rw [← coefficientIndex_val R q r i j]
  exact (coefficientIndex R q (r, (i, j))).isLt

theorem coefficientValues_a {q R : ℕ} (s : Scheme q R) (r : Fin R) (i j : Fin q) :
    (coefficientValues s).getD (r.val * q * q + i.val * q + j.val) 0 = s.a r i j := by
  have hIndex := coefficientRow_lt R q r i j
  have hGet : (coefficientValues s).getD (r.val * q * q + i.val * q + j.val) 0 =
      (coefficientBlock s.a).getD (r.val * q * q + i.val * q + j.val) 0 := by
    simp only [coefficientValues, List.append_assoc, List.getD]
    rw [List.getElem?_append_left (by simpa [coefficientBlock_length] using hIndex)]
  exact hGet.trans (coefficientBlock_value s.a r i j)

theorem coefficientValues_b {q R : ℕ} (s : Scheme q R) (r : Fin R) (i j : Fin q) :
    (coefficientValues s).getD (R * q * q + (r.val * q * q + i.val * q + j.val)) 0 = s.b r i j := by
  have hIndex := coefficientRow_lt R q r i j
  have hGet : (coefficientValues s).getD (R * q * q + (r.val * q * q + i.val * q + j.val)) 0 =
      (coefficientBlock s.b).getD (r.val * q * q + i.val * q + j.val) 0 := by
    simp only [coefficientValues, List.append_assoc, List.getD]
    rw [List.getElem?_append_right (by rw [coefficientBlock_length]; omega)]
    simp only [coefficientBlock_length, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [coefficientBlock_length] using hIndex)]
  exact hGet.trans (coefficientBlock_value s.b r i j)

theorem coefficientValues_c {q R : ℕ} (s : Scheme q R) (r : Fin R) (i j : Fin q) :
    (coefficientValues s).getD (2 * (R * q * q) + (r.val * q * q + i.val * q + j.val)) 0 = s.c r i j := by
  have hGet : (coefficientValues s).getD (2 * (R * q * q) + (r.val * q * q + i.val * q + j.val)) 0 =
      (coefficientBlock s.c).getD (r.val * q * q + i.val * q + j.val) 0 := by
    rw [show 2 * (R * q * q) + (r.val * q * q + i.val * q + j.val) =
      R * q * q + (R * q * q + (r.val * q * q + i.val * q + j.val)) by omega]
    simp only [coefficientValues, List.append_assoc, List.getD]
    rw [List.getElem?_append_right (by rw [coefficientBlock_length]; omega)]
    simp only [coefficientBlock_length, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by rw [coefficientBlock_length]; omega)]
    simp only [coefficientBlock_length, Nat.add_sub_cancel_left]
  exact hGet.trans (coefficientBlock_value s.c r i j)

def CoefficientTable {q R : ℕ} (s : Scheme q R) (memory : ℕ → ℝ) (base : ℕ) : Prop :=
  ∀ r : Fin R, ∀ i j : Fin q,
    memory (base + (r.val * q * q + i.val * q + j.val)) = (s.a r i j : ℝ) ∧
    memory (base + (R * q * q + (r.val * q * q + i.val * q + j.val))) = (s.b r i j : ℝ) ∧
    memory (base + (2 * (R * q * q) + (r.val * q * q + i.val * q + j.val))) = (s.c r i j : ℝ)

/-- Actual construction of all fixed coefficient words. The table predicate
is proved as output, and is not supplied as a memory oracle. -/
theorem coefficientProgram_correct {q R : ℕ} (s : Scheme q R) (base : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 5 = base) :
    ∃ final, execute (coefficientProgram s) (9 * (R * q * q) + 1) initial = some final ∧
      Halted (coefficientProgram s) final ∧ final.pc = 9 * (R * q * q) + 1 ∧
      final.indices 5 = base + 3 * (R * q * q) ∧ CoefficientTable s final.memory base ∧
      (∀ a, a < base ∨ base + 3 * (R * q * q) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 5 → i ≠ 6 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = initial.registers i) := by
  obtain ⟨final, he, hh, hp, hPtr, hw, hm, hi, hr⟩ :=
    NLARationalConstantTable.constantProgram_correct (coefficientValues s) base initial hpc hBase
  have hClock : 3 * (coefficientValues s).length + 1 = 9 * (R * q * q) + 1 := by
    rw [coefficientValues_length]
    omega
  refine ⟨final, ?_, hh, hp.trans hClock, ?_, ?_, ?_, hi, hr⟩
  · rw [← hClock]
    exact he
  · simpa [coefficientValues_length] using hPtr
  · intro r i j
    have hx := coefficientRow_lt R q r i j
    have ha := hw (r.val * q * q + i.val * q + j.val) (by rw [coefficientValues_length]; omega)
    have hb := hw (R * q * q + (r.val * q * q + i.val * q + j.val)) (by rw [coefficientValues_length]; omega)
    have hc := hw (2 * (R * q * q) + (r.val * q * q + i.val * q + j.val)) (by rw [coefficientValues_length]; omega)
    rw [coefficientValues_a] at ha
    rw [coefficientValues_b] at hb
    rw [coefficientValues_c] at hc
    exact ⟨ha, hb, hc⟩
  · intro a ha
    exact hm a (by simpa [coefficientValues_length] using ha)

/-- Load one fixed scheme coefficient using the runtime rank. The static
row/column offset and radix are literals; the coefficient itself is read from
its actual previously constructed ordinary real-word table. -/
def coefficientLoadProgram (q offset : ℕ) : Program := [
  .indexLiteral 67 (q * q) 1,
  .indexMul 67 65 67 2,
  .indexLiteral 68 offset 3,
  .indexAdd 67 67 68 4,
  .indexAdd 67 1023 67 5,
  .read 8 67 6,
  .halt]

theorem coefficientLoadProgram_length (q offset : ℕ) :
    (coefficientLoadProgram q offset).length = 7 := rfl

def coefficientLoadOutcome (s : MachineState) (q offset : ℕ) : MachineState :=
  let address := s.indices 1023 + (s.indices 65 * (q * q) + offset)
  {s with
    pc := 6
    indices := Function.update (Function.update s.indices 67 address) 68 offset
    registers := Function.update s.registers 8 (s.memory address)}

theorem coefficientLoad_execute (q offset : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (coefficientLoadProgram q offset) 6 s = some (coefficientLoadOutcome s q offset) := by
  simp [execute, step, coefficientLoadProgram, hpc, coefficientLoadOutcome]
  funext k
  by_cases h67 : k = 67
  · subst k; simp
  · by_cases h68 : k = 68
    · subst k; simp
    · simp [h67, h68]

theorem coefficientLoad_correct (q offset base rank : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hBase : s.indices 1023 = base) (hRank : s.indices 65 = rank) :
    ∃ final, execute (coefficientLoadProgram q offset) 6 s = some final ∧
      Halted (coefficientLoadProgram q offset) final ∧ final.pc = 6 ∧
      final.registers 8 = s.memory (base + (rank * q * q + offset)) ∧
      final.memory = s.memory ∧
      (∀ i, i ≠ 67 → i ≠ 68 → final.indices i = s.indices i) ∧
      (∀ i, i ≠ 8 → final.registers i = s.registers i) := by
  refine ⟨coefficientLoadOutcome s q offset, coefficientLoad_execute q offset s hpc, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simp [Halted, coefficientLoadOutcome, coefficientLoadProgram]
  · simp [coefficientLoadOutcome, hBase, hRank, Nat.mul_assoc]
  · intro i h67 h68
    simp [coefficientLoadOutcome, h67, h68]
  · intro i h8
    simp [coefficientLoadOutcome, h8]

theorem coefficientLoad_a {q R : ℕ} (scheme : Scheme q R) (base : ℕ)
    (r : Fin R) (i j : Fin q) (s : MachineState)
    (hpc : s.pc = 0) (hBase : s.indices 1023 = base) (hRank : s.indices 65 = r.val)
    (hTable : CoefficientTable scheme s.memory base) :
    ∃ final, execute (coefficientLoadProgram q (i.val * q + j.val)) 6 s = some final ∧
      Halted (coefficientLoadProgram q (i.val * q + j.val)) final ∧ final.pc = 6 ∧
      final.registers 8 = (scheme.a r i j : ℝ) ∧ final.memory = s.memory ∧
      (∀ k, k ≠ 67 → k ≠ 68 → final.indices k = s.indices k) ∧
      (∀ k, k ≠ 8 → final.registers k = s.registers k) := by
  obtain ⟨final, he, hh, hp, hw, hm, hi, hr⟩ :=
    coefficientLoad_correct q (i.val * q + j.val) base r.val s hpc hBase hRank
  refine ⟨final, he, hh, hp, ?_, hm, hi, hr⟩
  rw [hw]
  convert (hTable r i j).1 using 1 <;> congr 1 <;> omega

theorem coefficientLoad_b {q R : ℕ} (scheme : Scheme q R) (base : ℕ)
    (r : Fin R) (i j : Fin q) (s : MachineState)
    (hpc : s.pc = 0) (hBase : s.indices 1023 = base) (hRank : s.indices 65 = r.val)
    (hTable : CoefficientTable scheme s.memory base) :
    ∃ final, execute (coefficientLoadProgram q (R * q * q + (i.val * q + j.val))) 6 s = some final ∧
      Halted (coefficientLoadProgram q (R * q * q + (i.val * q + j.val))) final ∧ final.pc = 6 ∧
      final.registers 8 = (scheme.b r i j : ℝ) ∧ final.memory = s.memory ∧
      (∀ k, k ≠ 67 → k ≠ 68 → final.indices k = s.indices k) ∧
      (∀ k, k ≠ 8 → final.registers k = s.registers k) := by
  obtain ⟨final, he, hh, hp, hw, hm, hi, hr⟩ :=
    coefficientLoad_correct q (R * q * q + (i.val * q + j.val)) base r.val s hpc hBase hRank
  refine ⟨final, he, hh, hp, ?_, hm, hi, hr⟩
  rw [hw]
  convert (hTable r i j).2.1 using 1 <;> congr 1 <;> omega

theorem coefficientLoad_c {q R : ℕ} (scheme : Scheme q R) (base : ℕ)
    (r : Fin R) (i j : Fin q) (s : MachineState)
    (hpc : s.pc = 0) (hBase : s.indices 1023 = base) (hRank : s.indices 65 = r.val)
    (hTable : CoefficientTable scheme s.memory base) :
    ∃ final, execute (coefficientLoadProgram q (2 * (R * q * q) + (i.val * q + j.val))) 6 s = some final ∧
      Halted (coefficientLoadProgram q (2 * (R * q * q) + (i.val * q + j.val))) final ∧ final.pc = 6 ∧
      final.registers 8 = (scheme.c r i j : ℝ) ∧ final.memory = s.memory ∧
      (∀ k, k ≠ 67 → k ≠ 68 → final.indices k = s.indices k) ∧
      (∀ k, k ≠ 8 → final.registers k = s.registers k) := by
  obtain ⟨final, he, hh, hp, hw, hm, hi, hr⟩ :=
    coefficientLoad_correct q (2 * (R * q * q) + (i.val * q + j.val)) base r.val s hpc hBase hRank
  refine ⟨final, he, hh, hp, ?_, hm, hi, hr⟩
  rw [hw]
  convert (hTable r i j).2.2 using 1 <;> congr 1 <;> omega
/-- Charged ordinary Nat address arithmetic for one block. nSlot/baseSlot are
fixed register numbers, while their dimension/address contents are runtime data.
The address is base + factor*n² + 2*(row*m*n + column*m). -/
def blockAddressProgram (destination baseSlot nSlot factor row column : ℕ) : Program := [
  .indexMul 71 nSlot nSlot 1,
  .indexLiteral 72 factor 2,
  .indexMul 71 71 72 3,
  .indexLiteral 72 row 4,
  .indexMul 72 72 66 5,
  .indexMul 72 72 nSlot 6,
  .indexLiteral 73 column 7,
  .indexMul 73 73 66 8,
  .indexAdd 72 72 73 9,
  .indexAdd 72 72 72 10,
  .indexAdd 71 71 72 11,
  .indexAdd destination baseSlot 71 12,
  .halt]

theorem blockAddressProgram_length (destination baseSlot nSlot factor row column : ℕ) :
    (blockAddressProgram destination baseSlot nSlot factor row column).length = 13 := rfl

def blockAddressOutcome (s : MachineState) (destination baseSlot nSlot factor row column : ℕ) : MachineState :=
  let n := s.indices nSlot
  let m := s.indices 66
  let twiceBlock := 2 * (row * m * n + column * m)
  let offset := n * n * factor + twiceBlock
  {s with
    pc := 12
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      71 offset) 72 twiceBlock) 73 (column * m)) destination (s.indices baseSlot + offset)}

theorem blockAddress_execute (destination baseSlot nSlot factor row column : ℕ)
    (s : MachineState) (hpc : s.pc = 0)
    (hBase71 : baseSlot ≠ 71) (hBase72 : baseSlot ≠ 72) (hBase73 : baseSlot ≠ 73)
    (hN71 : nSlot ≠ 71) (hN72 : nSlot ≠ 72) (hN73 : nSlot ≠ 73) :
    execute (blockAddressProgram destination baseSlot nSlot factor row column) 12 s =
      some (blockAddressOutcome s destination baseSlot nSlot factor row column) := by
  simp [execute, step, blockAddressProgram, blockAddressOutcome, hpc,
    hBase71, hBase72, hBase73, hN71, hN72, hN73, two_mul]
  funext k
  by_cases hd : k = destination
  · subst k; simp
  · by_cases h71 : k = 71
    · subst k; simp [hd]
    · by_cases h72 : k = 72
      · subst k; simp [hd]
      · by_cases h73 : k = 73
        · subst k; simp [hd]
        · simp [hd, h71, h72, h73]

theorem blockAddress_correct (destination baseSlot nSlot factor row column base n m : ℕ)
    (s : MachineState) (hpc : s.pc = 0)
    (hBase71 : baseSlot ≠ 71) (hBase72 : baseSlot ≠ 72) (hBase73 : baseSlot ≠ 73)
    (hN71 : nSlot ≠ 71) (hN72 : nSlot ≠ 72) (hN73 : nSlot ≠ 73)
    (hBase : s.indices baseSlot = base) (hN : s.indices nSlot = n) (hM : s.indices 66 = m) :
    ∃ final, execute (blockAddressProgram destination baseSlot nSlot factor row column) 12 s = some final ∧
      Halted (blockAddressProgram destination baseSlot nSlot factor row column) final ∧ final.pc = 12 ∧
      final.indices destination = base + factor * n * n + 2 * (row * m * n + column * m) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ k, k ≠ destination → k ≠ 71 → k ≠ 72 → k ≠ 73 → final.indices k = s.indices k) := by
  refine ⟨blockAddressOutcome s destination baseSlot nSlot factor row column,
    blockAddress_execute destination baseSlot nSlot factor row column s hpc
      hBase71 hBase72 hBase73 hN71 hN72 hN73, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · simp [Halted, blockAddressOutcome, blockAddressProgram]
  · simp [blockAddressOutcome, hBase, hN, hM]
    ring
  · intro k hd h71 h72 h73
    simp [blockAddressOutcome, hd, h71, h72, h73]
/-- Concatenate actual halted kernels, consuming each replaced halt as one
ordinary copy-self jump. All jump addresses are fixed at compilation. -/
def chainCode : List Program → ℕ → ℕ → Program
  | [], _, _ => []
  | source :: rest, start, nextPC =>
    source.map (relocateInstruction start (.copy 0 0 (if rest = [] then nextPC else start + source.length))) ++
      chainCode rest (start + source.length) nextPC

theorem chainCode_length (sources : List Program) (start nextPC : ℕ) :
    (chainCode sources start nextPC).length = (sources.map List.length).sum := by
  induction sources generalizing start with
  | nil => rfl
  | cons source rest ih => simp [chainCode, ih]

def chainFragment (sources : List Program) (target : ℕ) : Fragment where
  size := (sources.map List.length).sum
  code := fun labels start => chainCode sources start (labels target)
  code_length := by intro labels start; exact chainCode_length sources start (labels target)

def zeroParentOutputSetup : Program := [
  .indexMul 0 64 64 1,
  .indexAdd 0 0 0 2,
  .halt]

def zeroChildInputsSetup : Program := [
  .indexMul 0 66 66 1,
  .indexAdd 0 0 0 2,
  .indexAdd 0 0 0 3,
  .indexAdd 16 70 1011 4,
  .halt]

def gatherSetup : Program := [
  .indexAdd 0 66 1011 1,
  .indexAdd 20 64 1011 2,
  .halt]

def childAxpySetup : Program := [
  .indexAdd 0 66 1011 1,
  .indexAdd 20 66 1011 2,
  .halt]

def resumeAxpySetup : Program := [
  .indexAdd 0 66 1011 1,
  .indexAdd 16 70 1011 2,
  .indexAdd 20 64 1011 3,
  .halt]

def stackPointerSetup : Program := [.indexAdd 5 1000 1011 1, .halt]

def childEnterSetup : Program := [
  .indexAdd 1000 5 1011 1,
  .indexAdd 1001 70 1011 2,
  .indexAdd 64 66 1011 3,
  .halt]

def recoverParentSetup : Program := [
  .indexMul 71 64 64 1,
  .indexLiteral 72 8 2,
  .indexMul 71 71 72 3,
  .indexSub 1001 1001 71 4,
  .indexAdd 1000 5 1011 5,
  .halt]

/-- One fixed coefficient term: gather an actual parent block, load the
runtime-rank rational coefficient, and add it into a materialized child input.
side = 0 chooses A and side = 1 chooses B; no branch on side occurs at runtime. -/
def childTermSources (q R side row column : ℕ) : List Program := [
  blockAddressProgram 16 1001 64 (2 * side) row column,
  blockAddressProgram 17 1001 64 6 0 0,
  gatherSetup,
  NLAMatrixBlockGather.blockGatherProgram,
  coefficientLoadProgram q (side * (R * q * q) + row * q + column),
  blockAddressProgram 16 1001 64 6 0 0,
  blockAddressProgram 17 70 66 (2 * side) 0 0,
  childAxpySetup,
  NLARealWeightedBlockAxpy.blockAxpyProgram]

/-- Each fixed q² output block reuses the same materialized recursive product.
The rank in register65 remains ordinary data throughout the shared loop. -/
def resumeTermSources (q R row column : ℕ) : List Program := [
  coefficientLoadProgram q (2 * (R * q * q) + row * q + column),
  blockAddressProgram 17 1001 64 4 row column,
  resumeAxpySetup,
  NLARealWeightedBlockAxpy.blockAxpyProgram]

def fixedBlockSources (q : ℕ) (term : ℕ → ℕ → List Program) : List Program :=
  (List.finRange q).flatMap (fun row => (List.finRange q).flatMap (fun column => term row.val column.val))

def recursiveInitSources (q : ℕ) : List Program := [
  blockAddressProgram 16 1001 64 4 0 0,
  zeroParentOutputSetup,
  NLAMemoryZero.zeroProgram,
  NLAFixedNaturalQuotient.quotientProgram q,
  [.indexLiteral 65 0 1, .halt]]

def prepareSources (q R : ℕ) : List Program :=
  [blockAddressProgram 70 1001 64 8 0 0,
    zeroChildInputsSetup, NLAMemoryZero.zeroProgram] ++
  fixedBlockSources q (childTermSources q R 0) ++
  fixedBlockSources q (childTermSources q R 1) ++
  [NLANaturalFrameMarshalling.metadataCopyProgram 3 64 8,
    stackPointerSetup, NLANaturalStackFrames.pushProgram 3, childEnterSetup]

def popSources : List Program := [
  blockAddressProgram 70 1001 64 4 0 0,
  stackPointerSetup,
  NLANaturalStackFrames.popProgram 3,
  NLANaturalFrameMarshalling.metadataCopyProgram 3 8 64,
  recoverParentSetup]

def resumeSources (q R : ℕ) : List Program :=
  fixedBlockSources q (resumeTermSources q R) ++ [[.indexAdd 65 65 1009 1, .halt]]

def branchFragment (make : (ℕ → ℕ) → Instruction) : Fragment where
  size := 1
  code := fun labels _ => [make labels]
  code_length := by intro labels start; rfl

def leafFragment (target : ℕ) : Fragment where
  size := 20
  code := fun labels start => leafCode start (labels target)
  code_length := by intro labels start; exact leafCode_length start (labels target)

/-- Nine fixed control stages: entry, leaf, recursive-init, rank guard,
prepare/call, return guard, pop, resume/accumulate, halt. This is a single
finite instruction list fixed by q/R, independent of the runtime dimension.
Its full execution/matrix/cost contract is a separate proof obligation. -/
def coreParts (q R : ℕ) : List Fragment := [
  branchFragment (fun labels => .indexBranchLT 1009 64 (labels 2) (labels 1)),
  leafFragment 5,
  chainFragment (recursiveInitSources q) 3,
  branchFragment (fun labels => .indexBranchLT 65 1008 (labels 4) (labels 5)),
  chainFragment (prepareSources q R) 0,
  branchFragment (fun labels => .indexBranchLT 1002 1000 (labels 6) (labels 8)),
  chainFragment popSources 7,
  chainFragment (resumeSources q R) 3,
  branchFragment (fun _ => .halt)]

def coreProgram (q R : ℕ) : Program := assemble (coreParts q R)

theorem coreParts_length (q R : ℕ) : (coreParts q R).length = 9 := rfl
def programSize (sources : List Program) : ℕ := (sources.map List.length).sum

theorem programSize_append (sources rest : List Program) :
    programSize (sources ++ rest) = programSize sources + programSize rest := by
  simp [programSize]

theorem programSize_flatMap_constant {α : Type} (points : List α) (term : α → List Program)
    (size : ℕ) (hSize : ∀ x, programSize (term x) = size) :
    programSize (points.flatMap term) = points.length * size := by
  induction points with
  | nil => simp [programSize]
  | cons x rest ih =>
    simp only [List.flatMap_cons, programSize_append, hSize, ih, List.length_cons]
    ring

theorem fixedBlockSources_size (q : ℕ) (term : ℕ → ℕ → List Program)
    (size : ℕ) (hSize : ∀ row column, programSize (term row column) = size) :
    programSize (fixedBlockSources q term) = q * q * size := by
  unfold fixedBlockSources
  have hInner : ∀ row : Fin q,
      programSize ((List.finRange q).flatMap (fun column => term row.val column.val)) = q * size := by
    intro row
    simpa using programSize_flatMap_constant (List.finRange q)
      (fun column => term row.val column.val) size (fun column => hSize row.val column.val)
  rw [programSize_flatMap_constant (List.finRange q) _ (q * size) hInner]
  simp [Nat.mul_assoc]

theorem childTermSources_size (q R side row column : ℕ) :
    programSize (childTermSources q R side row column) = 108 := by
  simp [programSize, childTermSources, blockAddressProgram_length,
    coefficientLoadProgram_length, gatherSetup, childAxpySetup,
    NLAMatrixBlockGather.blockGatherProgram_length,
    NLARealWeightedBlockAxpy.blockAxpyProgram_length]

theorem resumeTermSources_size (q R row column : ℕ) :
    programSize (resumeTermSources q R row column) = 47 := by
  simp [programSize, resumeTermSources, blockAddressProgram_length,
    coefficientLoadProgram_length, resumeAxpySetup,
    NLARealWeightedBlockAxpy.blockAxpyProgram_length]

theorem recursiveInitSources_size (q : ℕ) : programSize (recursiveInitSources q) = 35 := by
  simp [programSize, recursiveInitSources, blockAddressProgram_length,
    zeroParentOutputSetup, NLAMemoryZero.zeroProgram_length,
    NLAFixedNaturalQuotient.quotientProgram_length]

theorem prepareSources_size (q R : ℕ) : programSize (prepareSources q R) = 216 * q * q + 49 := by
  simp only [prepareSources, programSize_append]
  rw [fixedBlockSources_size q (childTermSources q R 0) 108 (childTermSources_size q R 0),
    fixedBlockSources_size q (childTermSources q R 1) 108 (childTermSources_size q R 1)]
  simp only [programSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    blockAddressProgram_length, zeroChildInputsSetup, NLAMemoryZero.zeroProgram_length,
    NLANaturalFrameMarshalling.metadataCopyProgram_length, stackPointerSetup,
    NLANaturalStackFrames.pushProgram_length, childEnterSetup, List.length_cons, List.length_nil]
  ring

theorem popSources_size : programSize popSources = 94 := by
  simp [programSize, popSources, blockAddressProgram_length, stackPointerSetup,
    NLANaturalStackFrames.popProgram_length,
    NLANaturalFrameMarshalling.metadataCopyProgram_length, recoverParentSetup]

theorem resumeSources_size (q R : ℕ) : programSize (resumeSources q R) = 47 * q * q + 2 := by
  simp only [resumeSources, programSize_append]
  rw [fixedBlockSources_size q (resumeTermSources q R) 47 (resumeTermSources_size q R)]
  simp [programSize]
  ring

/-- The whole controller is a fixed finite program. This code-length identity
is not a runtime theorem: actual repeated stages and recursive calls must still
be charged by the execution invariant. -/
theorem coreProgram_length (q R : ℕ) : (coreProgram q R).length = 263 * q * q + 204 := by
  simp only [coreProgram, assemble, assembleAt_length, coreParts,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    branchFragment, leafFragment, chainFragment]
  change 1 + (20 + (programSize (recursiveInitSources q) +
    (1 + (programSize (prepareSources q R) + (1 + (programSize popSources +
      (programSize (resumeSources q R) + (1 + 0)))))))) = _
  rw [recursiveInitSources_size, prepareSources_size, popSources_size, resumeSources_size]
  ring
/-- The first concrete source trace executes inside the actual chained list,
including the consumed copy-self boundary. Source trace premises are supplied
by each kernel's execution theorem, not by an uncharged call instruction. -/
theorem chain_head_execute (before after source : Program) (rest : List Program)
    (nextPC ticks : ℕ) (input output : MachineState)
    (he : execute source ticks {input with pc := 0} = some output)
    (hh : Halted source output) :
    execute (before ++ chainCode (source :: rest) before.length nextPC ++ after) (ticks + 1)
        {input with pc := before.length} =
      some {output with pc := if rest = [] then nextPC else before.length + source.length} := by
  have h := embedded_kernel_then_jump before source
    (chainCode rest (before.length + source.length) nextPC ++ after)
    (if rest = [] then nextPC else before.length + source.length) ticks
    {input with pc := 0} output he hh
  simpa [chainCode, embedProgram, List.append_assoc, relocateState] using h

def parentZeroReady (s : MachineState) : MachineState :=
  {s with pc := 2, indices := Function.update s.indices 0 (s.indices 64 * s.indices 64 + s.indices 64 * s.indices 64)}

theorem zeroParentOutputSetup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute zeroParentOutputSetup 2 s = some (parentZeroReady s) := by
  simp [execute, step, zeroParentOutputSetup, parentZeroReady, hpc]

def childZeroReady (s : MachineState) : MachineState :=
  let square := s.indices 66 * s.indices 66
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 0 ((square + square) + (square + square)))
      16 (s.indices 70)}

theorem zeroChildInputsSetup_execute (s : MachineState) (hpc : s.pc = 0)
    (hZero : s.indices 1011 = 0) :
    execute zeroChildInputsSetup 4 s = some (childZeroReady s) := by
  simp [execute, step, zeroChildInputsSetup, childZeroReady, hpc, hZero]

def stackPointerReady (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 5 (s.indices 1000)}

theorem stackPointerSetup_execute (s : MachineState) (hpc : s.pc = 0)
    (hZero : s.indices 1011 = 0) :
    execute stackPointerSetup 1 s = some (stackPointerReady s) := by
  simp [execute, step, stackPointerSetup, stackPointerReady, hpc, hZero]

def childEnterReady (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices
      1000 (s.indices 5)) 1001 (s.indices 70)) 64 (s.indices 66)}

theorem childEnterSetup_execute (s : MachineState) (hpc : s.pc = 0)
    (hZero : s.indices 1011 = 0) :
    execute childEnterSetup 3 s = some (childEnterReady s) := by
  simp [execute, step, childEnterSetup, childEnterReady, hpc, hZero]

def recoveredParent (s : MachineState) : MachineState :=
  let offset := s.indices 64 * s.indices 64 * 8
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      71 offset) 72 8) 1001 (s.indices 1001 - offset)) 1000 (s.indices 5)}

theorem recoverParentSetup_execute (s : MachineState) (hpc : s.pc = 0)
    (hZero : s.indices 1011 = 0) :
    execute recoverParentSetup 5 s = some (recoveredParent s) := by
  simp [execute, step, recoverParentSetup, recoveredParent, hpc, hZero]
  funext k
  by_cases h1000 : k = 1000
  · subst k; simp
  · by_cases h1001 : k = 1001
    · subst k; simp [h1000]
    · by_cases h71 : k = 71
      · subst k; simp [h1000, h1001]
      · by_cases h72 : k = 72
        · subst k; simp [h1000, h1001]
        · simp [h1000, h1001, h71, h72]
theorem branch_lt_execute (p : Program) (s : MachineState) (left right yesPC noPC : ℕ)
    (hFetch : p[s.pc]? = some (.indexBranchLT left right yesPC noPC))
    (hLess : s.indices left < s.indices right) :
    execute p 1 s = some {s with pc := yesPC} := by
  simp [execute, step, hFetch, hLess]

theorem branch_ge_execute (p : Program) (s : MachineState) (left right yesPC noPC : ℕ)
    (hFetch : p[s.pc]? = some (.indexBranchLT left right yesPC noPC))
    (hLess : ¬s.indices left < s.indices right) :
    execute p 1 s = some {s with pc := noPC} := by
  simp [execute, step, hFetch, hLess]

theorem assembled_branch_fetch (parts : List Fragment) (j : ℕ) (hj : j < parts.length)
    (make : (ℕ → ℕ) → Instruction) (hPart : parts[j] = branchFragment make) :
    (assemble parts)[fragmentOffset parts j]? = some (make (fragmentOffset parts)) := by
  obtain ⟨before, after, hp, hLength⟩ := assemble_fragment parts j hj
  rw [hPart] at hp
  have hProgram : assemble parts = before ++ [make (fragmentOffset parts)] ++ after := by
    simpa [branchFragment] using hp
  rw [hProgram, ← hLength]
  simpa using instruction_at_prefix before after (make (fragmentOffset parts))

def coreLabel (q R stage : ℕ) : ℕ := fragmentOffset (coreParts q R) stage

theorem core_entry_execute (q R n : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 0) (hOne : s.indices 1009 = 1) (hN : s.indices 64 = n) :
    execute (coreProgram q R) 1 s =
      some {s with pc := if 1 < n then coreLabel q R 2 else coreLabel q R 1} := by
  have hFetch := assembled_branch_fetch (coreParts q R) 0 (by simp [coreParts_length])
    (fun labels => .indexBranchLT 1009 64 (labels 2) (labels 1)) (by rfl)
  change (coreProgram q R)[coreLabel q R 0]? = _ at hFetch
  rw [← hpc] at hFetch
  by_cases hn : 1 < n
  · simpa [hn] using branch_lt_execute (coreProgram q R) s 1009 64
      (coreLabel q R 2) (coreLabel q R 1) hFetch (by simpa [hOne, hN] using hn)
  · simpa [hn] using branch_ge_execute (coreProgram q R) s 1009 64
      (coreLabel q R 2) (coreLabel q R 1) hFetch (by simpa [hOne, hN] using hn)

theorem core_rank_guard_execute (q R rank : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 3) (hRank : s.indices 65 = rank) (hR : s.indices 1008 = R) :
    execute (coreProgram q R) 1 s =
      some {s with pc := if rank < R then coreLabel q R 4 else coreLabel q R 5} := by
  have hFetch := assembled_branch_fetch (coreParts q R) 3 (by simp [coreParts_length])
    (fun labels => .indexBranchLT 65 1008 (labels 4) (labels 5)) (by rfl)
  change (coreProgram q R)[coreLabel q R 3]? = _ at hFetch
  rw [← hpc] at hFetch
  by_cases hr : rank < R
  · simpa [hr] using branch_lt_execute (coreProgram q R) s 65 1008
      (coreLabel q R 4) (coreLabel q R 5) hFetch (by simpa [hRank, hR] using hr)
  · simpa [hr] using branch_ge_execute (coreProgram q R) s 65 1008
      (coreLabel q R 4) (coreLabel q R 5) hFetch (by simpa [hRank, hR] using hr)

theorem core_return_guard_execute (q R stackBase cursor : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 5) (hStackBase : s.indices 1002 = stackBase)
    (hCursor : s.indices 1000 = cursor) :
    execute (coreProgram q R) 1 s =
      some {s with pc := if stackBase < cursor then coreLabel q R 6 else coreLabel q R 8} := by
  have hFetch := assembled_branch_fetch (coreParts q R) 5 (by simp [coreParts_length])
    (fun labels => .indexBranchLT 1002 1000 (labels 6) (labels 8)) (by rfl)
  change (coreProgram q R)[coreLabel q R 5]? = _ at hFetch
  rw [← hpc] at hFetch
  by_cases hr : stackBase < cursor
  · simpa [hr] using branch_lt_execute (coreProgram q R) s 1002 1000
      (coreLabel q R 6) (coreLabel q R 8) hFetch (by simpa [hStackBase, hCursor] using hr)
  · simpa [hr] using branch_ge_execute (coreProgram q R) s 1002 1000
      (coreLabel q R 6) (coreLabel q R 8) hFetch (by simpa [hStackBase, hCursor] using hr)

/-- Actual base-node trace in the complete fixed controller. It stops at the
shared return guard before that guard executes, which permits recursion inside
an arbitrary parent stack without an indirect return-label operation. -/
theorem core_leaf_execute (q R base : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 0) (hOne : s.indices 1009 = 1) (hN : s.indices 64 = 1)
    (hBase : s.indices Registers.activeBase = base) (hZero : s.indices Registers.zero = 0)
    (hTwo : s.indices Registers.two = 2) (hFour : s.indices Registers.four = 4) :
    ∃ final, execute (coreProgram q R) 21 s = some final ∧ final.pc = coreLabel q R 5 ∧
      NLAComplexScalarProduct.complexWord final.memory (base + 4) =
        NLAComplexScalarProduct.complexWord s.memory base * NLAComplexScalarProduct.complexWord s.memory (base + 2) ∧
      (∀ a, a ≠ base + 4 → a ≠ base + 5 → final.memory a = s.memory a) ∧
      (∀ i, 19 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = s.registers i) := by
  have hEntry : execute (coreProgram q R) 1 s = some {s with pc := coreLabel q R 1} := by
    simpa using core_entry_execute q R 1 s hpc hOne hN
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 1
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[1]'(by simp [coreParts_length]) = leafFragment 5 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ leafCode (coreLabel q R 1) (coreLabel q R 5) ++ after at hProgram
  change before.length = coreLabel q R 1 at hLength
  rw [← hLength] at hProgram
  obtain ⟨final, he, hp, hz, hm, hi, hr⟩ := leaf_stage before after (coreLabel q R 5) base
    {s with pc := coreLabel q R 1} (by simp [hLength]) hBase hZero hTwo hFour
  rw [← hProgram] at he
  refine ⟨final, ?_, hp, hz, hm, hi, hr⟩
  rw [show 21 = 1 + 20 by decide, execute_add, hEntry, Option.bind_some]
  exact he
/-- A finite derivation of actual source-kernel executions. This is an internal
compiler certificate: a concrete stage must construct it from the corresponding
execute theorems. It is not an extra instruction or a supplied runtime oracle. -/
inductive ChainExecution : List Program → MachineState → ℕ → MachineState → Prop
  | nil (s : MachineState) : ChainExecution [] s 0 s
  | cons (source : Program) (rest : List Program) (input middle output : MachineState)
      (ticks tailTicks : ℕ)
      (first : execute source ticks {input with pc := 0} = some middle)
      (halted : Halted source middle)
      (tail : ChainExecution rest middle tailTicks output) :
      ChainExecution (source :: rest) input (ticks + 1 + tailTicks) output

/-- Compilation preserves these actual traces and charges every replaced halt
as its actual one-step fixed jump, including the final jump to the next stage. -/
theorem chainExecution_compile {sources : List Program} {input output : MachineState} {ticks : ℕ}
    (trace : ChainExecution sources input ticks output) (before after : Program) (nextPC : ℕ) :
    execute (before ++ chainCode sources before.length nextPC ++ after) ticks
      {input with pc := before.length} =
        some {output with pc := if sources = [] then before.length else nextPC} := by
  induction trace generalizing before after nextPC with
  | nil s => simp [execute]
  | cons source rest input middle output ticks tailTicks first halted tail ih =>
    cases rest with
    | nil =>
      cases tail
      simpa using chain_head_execute before after source [] nextPC ticks input middle first halted
    | cons nextSource more =>
      let sourceCode := source.map (relocateInstruction before.length
        (.copy 0 0 (before.length + source.length)))
      let expandedBefore := before ++ sourceCode
      have hLength : expandedBefore.length = before.length + source.length := by
        simp [expandedBefore, sourceCode]
      have hProgram : before ++ chainCode (source :: nextSource :: more) before.length nextPC ++ after =
          expandedBefore ++ chainCode (nextSource :: more) expandedBefore.length nextPC ++ after := by
        simp [chainCode, expandedBefore, sourceCode, List.append_assoc]
      have hFirst : execute (before ++ chainCode (source :: nextSource :: more) before.length nextPC ++ after)
          (ticks + 1) {input with pc := before.length} = some {middle with pc := expandedBefore.length} := by
        simpa [hLength] using chain_head_execute before after source (nextSource :: more)
          nextPC ticks input middle first halted
      have hTail := ih expandedBefore after nextPC
      rw [show ticks + 1 + tailTicks = (ticks + 1) + tailTicks by omega,
        execute_add, hFirst, Option.bind_some]
      simpa [← hProgram] using hTail
/-- Concrete recursive initialization: ordinary address/count arithmetic,
actual zero stores, actual quotient loop and a charged rank-zero assignment.
This certificate is constructed here, rather than supplied by a caller. -/
theorem recursiveInitSources_trace (q n base : ℕ) (hq : 0 < q) (s : MachineState)
    (hN : s.indices 64 = n) (hBase : s.indices 1001 = base) :
    ∃ ticks final, ChainExecution (recursiveInitSources q) s ticks final ∧
      ticks ≤ 8 * n * n + 3 * (n / q) + 30 ∧
      final.indices 64 = n ∧ final.indices 65 = 0 ∧ final.indices 66 = n / q ∧
      (∀ j < 2 * n * n, final.memory (base + 4 * n * n + j) = 0) ∧
      (∀ a, a < base + 4 * n * n ∨ base + 6 * n * n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let addressed := blockAddressOutcome {s with pc := 0} 16 1001 64 4 0 0
  have hAddress := blockAddress_execute 16 1001 64 4 0 0 {s with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 16 1001 64 4 0 0) 12 {s with pc := 0} = some addressed at hAddress
  have hAddressHalt : Halted (blockAddressProgram 16 1001 64 4 0 0) addressed := by
    simp [Halted, addressed, blockAddressOutcome, blockAddressProgram]
  have hAddressN : addressed.indices 64 = n := by simp [addressed, blockAddressOutcome, hN]
  have hAddressPointer : addressed.indices 16 = base + 4 * n * n := by
    simp [addressed, blockAddressOutcome, hN, hBase]
    ring
  let counted := parentZeroReady {addressed with pc := 0}
  have hCount := zeroParentOutputSetup_execute {addressed with pc := 0} rfl
  change execute zeroParentOutputSetup 2 {addressed with pc := 0} = some counted at hCount
  have hCountHalt : Halted zeroParentOutputSetup counted := by
    simp [Halted, counted, parentZeroReady, zeroParentOutputSetup]
  have hCountN : counted.indices 64 = n := by simp [counted, parentZeroReady, hAddressN]
  have hCountWords : counted.indices 0 = 2 * n * n := by
    simp [counted, parentZeroReady, hAddressN]
    ring
  have hCountPointer : counted.indices 16 = base + 4 * n * n := by
    simpa [counted, parentZeroReady] using hAddressPointer
  obtain ⟨zeroTicks, cleared, hClear, hClearHalt, hClearPC, hClearTicks, hZeros, hMemory,
      hCountOut, hEndPointer, hClearIndices, hClearRegisters⟩ :=
    NLAMemoryZero.zeroProgram_correct (2 * n * n) (base + 4 * n * n)
      {counted with pc := 0} rfl hCountWords hCountPointer
  have hClearN : cleared.indices 64 = n := (hClearIndices 64 (by decide)).trans hCountN
  obtain ⟨quotientTicks, divided, hDivide, hDivideHalt, hDividePC, hQuotient, hRemainder,
      hDivideMemory, hDivideRegisters, hDivideIndices, hDivideTicks, hDivideBound⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_div_mod q hq {cleared with pc := 0} rfl
  have hDividedN : divided.indices 64 = n :=
    (hDivideIndices 64 (by decide) (by decide) (by decide) (by decide)).trans hClearN
  have hDividedM : divided.indices 66 = n / q := by simpa [hClearN] using hQuotient
  have hClock : quotientTicks = 3 * (n / q) + 5 := by simpa [hClearN] using hDivideTicks
  let final : MachineState := {divided with pc := 1, indices := Function.update divided.indices 65 0}
  have hRank : execute [.indexLiteral 65 0 1, .halt] 1 {divided with pc := 0} = some final := by
    simp [execute, step, final]
  have hRankHalt : Halted [.indexLiteral 65 0 1, .halt] final := by simp [Halted, final]
  have hTrace : ChainExecution (recursiveInitSources q) s
      (12 + 1 + (2 + 1 + (zeroTicks + 1 + (quotientTicks + 1 + (1 + 1 + 0))))) final := by
    unfold recursiveInitSources
    refine ChainExecution.cons _ _ _ _ _ _ _ hAddress hAddressHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hCount hCountHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hClear hClearHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hDivide hDivideHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hRank hRankHalt ?_
    exact ChainExecution.nil final
  refine ⟨_, final, hTrace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hClock]
    nlinarith
  · simpa [final] using hDividedN
  · simp [final]
  · simpa [final] using hDividedM
  · intro j hj
    change divided.memory (base + 4 * n * n + j) = 0
    rw [hDivideMemory]
    exact hZeros j hj
  · intro a ha
    change divided.memory a = s.memory a
    rw [hDivideMemory]
    have hEnd : base + 4 * n * n + 2 * n * n = base + 6 * n * n := by ring
    have hm := hMemory a (by simpa only [hEnd] using ha)
    exact hm
  · intro i hi
    change (Function.update divided.indices 65 0) i = s.indices i
    rw [Function.update_of_ne (by omega : i ≠ 65),
      hDivideIndices i (by omega) (by omega) (by omega) (by omega), hClearIndices i (by omega)]
    simp [counted, parentZeroReady, addressed, blockAddressOutcome,
      Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 71), Function.update_of_ne (by omega : i ≠ 72),
      Function.update_of_ne (by omega : i ≠ 73)]
  · intro i hi
    change divided.registers i = s.registers i
    rw [hDivideRegisters]
    exact hClearRegisters i hi

/-- The constructed initialization certificate executes inside the complete
fixed program, ending at its actual rank-guard instruction. -/
theorem core_recursive_init_execute (q R n base : ℕ) (hq : 0 < q) (s : MachineState)
    (hpc : s.pc = coreLabel q R 2) (hN : s.indices 64 = n) (hBase : s.indices 1001 = base) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧
      final.pc = coreLabel q R 3 ∧ ticks ≤ 8 * n * n + 3 * (n / q) + 30 ∧
      final.indices 64 = n ∧ final.indices 65 = 0 ∧ final.indices 66 = n / q ∧
      (∀ j < 2 * n * n, final.memory (base + 4 * n * n + j) = 0) ∧
      (∀ a, a < base + 4 * n * n ∨ base + 6 * n * n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, result, hTrace, ht, hn, hr, hm, hz, hMemory, hIndices, hRegisters⟩ :=
    recursiveInitSources_trace q n base hq s hN hBase
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 2
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[2]'(by simp [coreParts_length]) = chainFragment (recursiveInitSources q) 3 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode (recursiveInitSources q) (coreLabel q R 2) (coreLabel q R 3) ++ after at hProgram
  change before.length = coreLabel q R 2 at hLength
  have he := chainExecution_compile hTrace before after (coreLabel q R 3)
  have hStart : {s with pc := before.length} = s := by rw [hLength, ← hpc]
  rw [hStart] at he
  have hNonempty : recursiveInitSources q ≠ [] := by simp [recursiveInitSources]
  simp only [if_neg hNonempty] at he
  rw [hLength, ← hProgram] at he
  exact ⟨ticks, {result with pc := coreLabel q R 3}, he, rfl, ht, hn, hr, hm, hz, hMemory, hIndices, hRegisters⟩
/-- The actual real-word coefficient action is the exact rational scalar
extension used by the algebraic bilinear-scheme certificate. -/
theorem rational_complex_action (a : ℚ) (z : ℂ) : ((a : ℝ) : ℂ) * z = a • z := by
  simp [Algebra.smul_def]
/-- The base case states the actual ordinary-memory matrix product, in addition
to the scalar arithmetic trace. No output matrix is supplied as a witness. -/
theorem core_leaf_matrix_execute (q R base : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 0) (hOne : s.indices 1009 = 1) (hN : s.indices 64 = 1)
    (hBase : s.indices Registers.activeBase = base) (hZero : s.indices Registers.zero = 0)
    (hTwo : s.indices Registers.two = 2) (hFour : s.indices Registers.four = 4) :
    ∃ final, execute (coreProgram q R) 21 s = some final ∧ final.pc = coreLabel q R 5 ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory (base + 4) 1 =
        NLAMatrixMemoryRefinement.readMatrix s.memory base 1 *
          NLAMatrixMemoryRefinement.readMatrix s.memory (base + 2) 1 ∧
      (∀ a, a ≠ base + 4 → a ≠ base + 5 → final.memory a = s.memory a) ∧
      (∀ i, 19 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨final, he, hp, hz, hm, hi, hr⟩ :=
    core_leaf_execute q R base s hpc hOne hN hBase hZero hTwo hFour
  refine ⟨final, he, hp, ?_, hm, hi, hr⟩
  ext i j
  have hi0 : i = 0 := Subsingleton.elim _ _
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  simpa [NLAMatrixMemoryRefinement.readMatrix, NLAMatrixBlockGather.complexWord,
    NLAComplexScalarProduct.complexWord, Matrix.mul_apply] using hz

/-- Recursive initialization derives the zero output matrix from the actually
written words, while exposing the computed quotient for the subsequent child. -/
theorem core_recursive_init_matrix_execute (q R n base : ℕ) (hq : 0 < q) (s : MachineState)
    (hpc : s.pc = coreLabel q R 2) (hN : s.indices 64 = n) (hBase : s.indices 1001 = base) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧
      final.pc = coreLabel q R 3 ∧ ticks ≤ 8 * n * n + 3 * (n / q) + 30 ∧
      final.indices 64 = n ∧ final.indices 65 = 0 ∧ final.indices 66 = n / q ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory (base + 4 * n * n) n = 0 ∧
      (∀ a, a < base + 4 * n * n ∨ base + 6 * n * n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, he, hp, ht, hn, hr, hm, hz, hMemory, hIndices, hRegisters⟩ :=
    core_recursive_init_execute q R n base hq s hpc hN hBase
  exact ⟨ticks, final, he, hp, ht, hn, hr, hm,
    NLAMatrixMemoryRefinement.readMatrix_zero final.memory (base + 4 * n * n) n hz,
    hMemory, hIndices, hRegisters⟩
def gatherArgumentsReady (s : MachineState) : MachineState :=
  {s with pc := 2, indices := Function.update (Function.update s.indices 0 (s.indices 66)) 20 (s.indices 64)}

theorem gatherSetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute gatherSetup 2 s = some (gatherArgumentsReady s) := by
  simp [execute, step, gatherSetup, gatherArgumentsReady, hpc, hZero]

def childAxpyArgumentsReady (s : MachineState) : MachineState :=
  {s with pc := 2, indices := Function.update (Function.update s.indices 0 (s.indices 66)) 20 (s.indices 66)}

theorem childAxpySetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute childAxpySetup 2 s = some (childAxpyArgumentsReady s) := by
  simp [execute, step, childAxpySetup, childAxpyArgumentsReady, hpc, hZero]

def resumeAxpyArgumentsReady (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices
      0 (s.indices 66)) 16 (s.indices 70)) 20 (s.indices 64)}

theorem resumeAxpySetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute resumeAxpySetup 3 s = some (resumeAxpyArgumentsReady s) := by
  simp [execute, step, resumeAxpySetup, resumeAxpyArgumentsReady, hpc, hZero]

/-- The matrix-node data and protected global constants used by term kernels.
This records ordinary Nat-register equality only; no matrix or cost conclusion
is included in this frame predicate. -/
def CoreMetadataFrame (initial final : MachineState) : Prop :=
  ∀ i, i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 70 ∨ 74 ≤ i → final.indices i = initial.indices i

theorem coreMetadata_refl (s : MachineState) : CoreMetadataFrame s s := by intro i hi; rfl

theorem coreMetadata_trans {a b c : MachineState} (hab : CoreMetadataFrame a b) (hbc : CoreMetadataFrame b c) :
    CoreMetadataFrame a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

theorem coreMetadata_of_high {initial final : MachineState}
    (h : ∀ i, 9 ≤ i → final.indices i = initial.indices i) : CoreMetadataFrame initial final := by
  intro i hi
  exact h i (by omega)

theorem blockAddress_coreMetadata (s : MachineState) (destination baseSlot nSlot factor row column : ℕ)
    (hDest : destination = 16 ∨ destination = 17) :
    CoreMetadataFrame s (blockAddressOutcome s destination baseSlot nSlot factor row column) := by
  intro i hi
  simp [blockAddressOutcome, Function.update_of_ne (by omega : i ≠ destination),
    Function.update_of_ne (by omega : i ≠ 71), Function.update_of_ne (by omega : i ≠ 72),
    Function.update_of_ne (by omega : i ≠ 73)]

theorem coefficientLoad_coreMetadata (s : MachineState) (q offset : ℕ) :
    CoreMetadataFrame s (coefficientLoadOutcome s q offset) := by
  intro i hi
  simp [coefficientLoadOutcome, Function.update_of_ne (by omega : i ≠ 67),
    Function.update_of_ne (by omega : i ≠ 68)]

theorem gatherArguments_coreMetadata (s : MachineState) : CoreMetadataFrame s (gatherArgumentsReady s) := by
  intro i hi
  simp [gatherArgumentsReady, Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 20)]

theorem childAxpyArguments_coreMetadata (s : MachineState) : CoreMetadataFrame s (childAxpyArgumentsReady s) := by
  intro i hi
  simp [childAxpyArgumentsReady, Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 20)]

theorem resumeAxpyArguments_coreMetadata (s : MachineState) : CoreMetadataFrame s (resumeAxpyArgumentsReady s) := by
  intro i hi
  simp [resumeAxpyArgumentsReady, Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 20)]
end NLAUniformMatrixScheduler
