module

public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

noncomputable section
namespace NLAMatrixConjugateTranspose
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open scoped ComplexConjugate

/-- Fixed nested-loop ordinary-word transpose/conjugation. No conjugation,
transpose, norm or matrix opcode is used. Source16/output17, dimension0. -/
def transposeProgram : Program := [
  .indexLiteral 3 0 1,
  .indexLiteral 4 1 2,
  .indexLiteral 5 2 3,
  .indexMul 6 0 5 4,
  .indexLiteral 1 0 5,
  .literal 2 0 6,
  .indexBranchLT 1 0 7 25,
  .indexMul 7 1 5 8,
  .indexAdd 8 17 7 9,
  .indexLiteral 2 0 10,
  .indexBranchLT 2 0 11 23,
  .read 0 16 12,
  .indexAdd 16 16 4 13,
  .read 1 16 14,
  .indexAdd 16 16 4 15,
  .write 8 0 16,
  .indexAdd 8 8 4 17,
  .sub 1 2 1 18,
  .write 8 1 19,
  .indexSub 8 8 4 20,
  .indexAdd 8 8 6 21,
  .indexAdd 2 2 4 22,
  .copy 0 0 10,
  .indexAdd 1 1 4 24,
  .copy 0 0 6,
  .halt]

theorem transposeProgram_length : transposeProgram.length = 26 := rfl

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 3 0) 4 1) 5 2) 6 (2*s.indices 0)) 1 0
    registers := Function.update s.registers 2 0}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute transposeProgram 6 s = some (ready s) := by
  simp [execute,step,transposeProgram,hpc,ready,Nat.mul_comm]

def rowReady (s : MachineState) : MachineState :=
  {s with
    pc := 10
    indices := Function.update (Function.update (Function.update s.indices
      7 (2*s.indices 1)) 8 (s.indices 17+2*s.indices 1)) 2 0}

theorem row_prepare_execute (s : MachineState) (hpc : s.pc = 6)
    (hRow : s.indices 1 < s.indices 0) (hTwo : s.indices 5 = 2) :
    execute transposeProgram 4 s = some (rowReady s) := by
  simp [execute,step,transposeProgram,hpc,hRow,hTwo,rowReady,Nat.mul_comm]

def roundResult (s : MachineState) : MachineState :=
  {s with
    pc := 10
    indices := Function.update (Function.update (Function.update s.indices
      16 (s.indices 16+2)) 8 (s.indices 8+s.indices 6)) 2 (s.indices 2+1)
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 16)))
      1 (-s.memory (s.indices 16+1))
    memory := Function.update (Function.update s.memory (s.indices 8) (s.memory (s.indices 16)))
      (s.indices 8+1) (-s.memory (s.indices 16+1))}

/-- One actual13-transition inner iteration includes its guard, both source
reads, both stores, sign change, pointer arithmetic, increment and jump. -/
theorem round_execute (s : MachineState) (hpc : s.pc = 10)
    (hColumn : s.indices 2 < s.indices 0) (hOne : s.indices 4 = 1)
    (hZero : s.registers 2 = 0) :
    execute transposeProgram 13 s = some (roundResult s) := by
  simp [execute,step,transposeProgram,hpc,hColumn,hOne,hZero,roundResult]

theorem round_memory_frame (s : MachineState) (a : ℕ)
    (h0 : a ≠ s.indices 8) (h1 : a ≠ s.indices 8+1) :
    (roundResult s).memory a = s.memory a := by
  simp [roundResult,Function.update_of_ne h0,Function.update_of_ne h1]

theorem round_word (s : MachineState) :
    NLAMatrixBlockGather.complexWord (roundResult s).memory (s.indices 8) 0 =
      star (NLAMatrixBlockGather.complexWord s.memory (s.indices 16) 0) := by
  apply Complex.ext <;> simp [roundResult,NLAMatrixBlockGather.complexWord]

theorem round_indices_frame (s : MachineState) (r : ℕ) (h16 : r ≠ 16)
    (h8 : r ≠ 8) (h2 : r ≠ 2) : (roundResult s).indices r = s.indices r := by
  simp [roundResult,h16,h8,h2]

theorem round_registers_frame (s : MachineState) (r : ℕ) (hr : 3 ≤ r) :
    (roundResult s).registers r = s.registers r := by
  simp [roundResult,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1)]

theorem row_exit_execute (s : MachineState) (hpc : s.pc = 10)
    (hColumn : s.indices 2 = s.indices 0) :
    execute transposeProgram 1 s = some {s with pc := 23} := by
  simp [execute,step,transposeProgram,hpc,hColumn]

theorem outer_increment_execute (s : MachineState) (hpc : s.pc = 23) (hOne : s.indices 4 = 1) :
    execute transposeProgram 2 s = some {s with
      pc := 6
      indices := Function.update s.indices 1 (s.indices 1+1)} := by
  simp [execute,step,transposeProgram,hpc,hOne]

theorem outer_exit_execute (s : MachineState) (hpc : s.pc = 6)
    (hRow : s.indices 1 = s.indices 0) :
    execute transposeProgram 1 s = some {s with pc := 25} ∧
      Halted transposeProgram {s with pc := 25} := by
  simp [execute,step,transposeProgram,hpc,hRow,Halted]

theorem clock_bound (n : ℕ) : 13*n*n+7*n+7 ≤ 27*(n*n+1) := by
  nlinarith only [sq_nonneg (n:ℤ)]

structure FixedContext (n destination : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 0 = n
  one : s.indices 4 = 1
  two : s.indices 5 = 2
  stride : s.indices 6 = 2*n
  output : s.indices 17 = destination
  zero : s.registers 2 = 0

theorem fixed_with_pc (n destination pc : ℕ) (s : MachineState)
    (h : FixedContext n destination s) : FixedContext n destination {s with pc := pc} := by
  rcases h with ⟨h0,h4,h5,h6,h17,hz⟩
  exact ⟨h0,h4,h5,h6,h17,hz⟩

theorem fixed_round (n destination : ℕ) (s : MachineState)
    (h : FixedContext n destination s) : FixedContext n destination (roundResult s) := by
  rcases h with ⟨h0,h4,h5,h6,h17,hz⟩
  constructor <;> simp_all [roundResult]

theorem fixed_rowReady (n destination : ℕ) (s : MachineState)
    (h : FixedContext n destination s) : FixedContext n destination (rowReady s) := by
  rcases h with ⟨h0,h4,h5,h6,h17,hz⟩
  constructor <;> simp_all [rowReady]

theorem cell_index_injective (n r₁ r₂ c₁ c₂ : ℕ) (hr₁ : r₁ < n) (hr₂ : r₂ < n)
    (h : n*c₁+r₁ = n*c₂+r₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hMod := congrArg (fun x => x%n) h
  have hRow : r₁ = r₂ := by
    simpa only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt hr₁,
      Nat.mod_eq_of_lt hr₂] using hMod
  have hN : 0 < n := by omega
  have hColumn : c₁ = c₂ := by
    by_contra hc
    rcases lt_or_gt_of_ne hc with hlt|hgt
    · have hm := Nat.mul_lt_mul_of_pos_left hlt hN
      omega
    · have hm := Nat.mul_lt_mul_of_pos_left hgt hN
      omega
  exact ⟨hRow,hColumn⟩

def MemoryFrame (n destination : ℕ) (original memory : ℕ → ℝ) : Prop :=
  ∀ a, a < destination ∨ destination+2*(n*n) ≤ a → memory a = original a

def Partial (n source destination : ℕ) (original : ℕ → ℝ) (row column : ℕ)
    (memory : ℕ → ℝ) : Prop :=
  ∀ r < n, ∀ c < n, r < row ∨ (r = row ∧ c < column) →
    NLAMatrixBlockGather.complexWord memory destination (n*c+r) =
      star (NLAMatrixBlockGather.complexWord original source (n*r+c))

theorem original_source_word (n source destination r c : ℕ) (original memory : ℕ → ℝ)
    (hr : r < n) (hc : c < n)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source)
    (hFrame : MemoryFrame n destination original memory) :
    NLAMatrixBlockGather.complexWord memory source (n*r+c) =
      NLAMatrixBlockGather.complexWord original source (n*r+c) := by
  have hCell := rowMajor_lt n r c hr hc
  apply Complex.ext <;> apply hFrame <;> rcases hSeparate with h|h <;> omega

theorem round_relative_word_frame (s : MachineState) (destination v w : ℕ)
    (hPointer : s.indices 8 = destination+2*v) (hDifferent : w ≠ v) :
    NLAMatrixBlockGather.complexWord (roundResult s).memory destination w =
      NLAMatrixBlockGather.complexWord s.memory destination w := by
  apply Complex.ext <;> apply round_memory_frame <;> rw [hPointer] <;> omega

theorem round_frame (n destination i j : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hi : i < n) (hj : j < n) (hPointer : s.indices 8 = destination+2*(n*j+i))
    (hFrame : MemoryFrame n destination original s.memory) :
    MemoryFrame n destination original (roundResult s).memory := by
  have hCell := rowMajor_lt n j i hj hi
  intro a ha
  rw [round_memory_frame s a (by rw [hPointer];omega) (by rw [hPointer];omega)]
  exact hFrame a ha

theorem round_partial (n source destination i j : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hi : i < n) (hj : j < n)
    (hSource : s.indices 16 = source+2*(n*i+j))
    (hPointer : s.indices 8 = destination+2*(n*j+i))
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source)
    (hFrame : MemoryFrame n destination original s.memory)
    (hPartial : Partial n source destination original i j s.memory) :
    Partial n source destination original i (j+1) (roundResult s).memory := by
  intro r hr c hc hSeen
  by_cases hHit : r = i ∧ c = j
  · rcases hHit with ⟨hrEq,hcEq⟩
    subst r
    subst c
    have hw := round_word s
    rw [hPointer,hSource] at hw
    have hInput := original_source_word n source destination i j original s.memory hi hj hSeparate hFrame
    have hWord : NLAMatrixBlockGather.complexWord (roundResult s).memory destination (n*j+i) =
        star (NLAMatrixBlockGather.complexWord s.memory source (n*i+j)) := by
      simpa only [NLAMatrixBlockGather.complexWord,Nat.mul_zero,Nat.add_zero] using hw
    exact hWord.trans (congrArg star hInput)
  · have hDifferent : n*c+r ≠ n*j+i := by
      intro heq
      exact hHit (cell_index_injective n r i c j hr hi heq)
    rw [round_relative_word_frame s destination (n*j+i) (n*c+r) hPointer hDifferent]
    apply hPartial r hr c hc
    omega

theorem inner_loop (n source destination i remaining j : ℕ) (original : ℕ → ℝ)
    (hi : i < n) (hCount : j+remaining = n)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source)
    (s : MachineState) (hpc : s.pc = 10) (hFixed : FixedContext n destination s)
    (hRow : s.indices 1 = i) (hColumn : s.indices 2 = j)
    (hSource : s.indices 16 = source+2*(n*i+j))
    (hPointer : s.indices 8 = destination+2*(n*j+i))
    (hFrame : MemoryFrame n destination original s.memory)
    (hPartial : Partial n source destination original i j s.memory) :
    ∃ final, execute transposeProgram (13*remaining+1) s = some final ∧ final.pc = 23 ∧
      FixedContext n destination final ∧ final.indices 1 = i ∧ final.indices 2 = n ∧
      final.indices 16 = source+2*(n*(i+1)) ∧ MemoryFrame n destination original final.memory ∧
      Partial n source destination original i n final.memory ∧
      (∀ r, 9 ≤ r → r ≠ 16 → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = n := by omega
    have he := row_exit_execute s hpc (hColumn.trans (hj.trans hFixed.dimension.symm))
    refine ⟨{s with pc := 23},he,rfl,fixed_with_pc n destination 23 s hFixed,hRow,hColumn.trans hj,?_,hFrame,?_,
      (by intro r hr h16;rfl),(by intro r hr;rfl)⟩
    · change s.indices 16 = _
      rw [hSource,hj]
      ring
    · simpa only [hj] using hPartial
  | succ remaining ih =>
    have hj : j < n := by omega
    have heRound := round_execute s hpc (by rw [hColumn,hFixed.dimension];exact hj)
      hFixed.one hFixed.zero
    have hSourceNext : (roundResult s).indices 16 = source+2*(n*i+(j+1)) := by
      simp [roundResult,hSource]
      omega
    have hPointerNext : (roundResult s).indices 8 = destination+2*(n*(j+1)+i) := by
      simp only [roundResult,Function.update_apply,show (8:ℕ) ≠ 2 by decide,ite_false,
        ite_true,hPointer,hFixed.stride]
      ring
    obtain ⟨final,he,hpcFinal,hFixedFinal,hRowFinal,hColumnFinal,hSourceFinal,hFrameFinal,
        hPartialFinal,hIndexFinal,hRealFinal⟩ :=
      ih (j+1) (by omega) (roundResult s) rfl (fixed_round n destination s hFixed)
        (by simpa [roundResult] using hRow) (by simp [roundResult,hColumn])
        hSourceNext hPointerNext (round_frame n destination i j original s hi hj hPointer hFrame)
        (round_partial n source destination i j original s hi hj hSource hPointer hSeparate hFrame hPartial)
    have hTrace : execute transposeProgram (13*(remaining+1)+1) s = some final := by
      rw [show 13*(remaining+1)+1 = 13+(13*remaining+1) by omega,execute_add,
        heRound,Option.bind_some,he]
    refine ⟨final,hTrace,hpcFinal,hFixedFinal,hRowFinal,hColumnFinal,hSourceFinal,
      hFrameFinal,hPartialFinal,?_,?_⟩
    · intro r hr h16
      exact (hIndexFinal r hr h16).trans (round_indices_frame s r h16 (by omega) (by omega))
    · intro r hr
      exact (hRealFinal r hr).trans (round_registers_frame s r hr)

theorem outer_loop (n source destination remaining i : ℕ) (original : ℕ → ℝ)
    (hCount : i+remaining = n)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source)
    (s : MachineState) (hpc : s.pc = 6) (hFixed : FixedContext n destination s)
    (hRow : s.indices 1 = i) (hSource : s.indices 16 = source+2*(n*i))
    (hFrame : MemoryFrame n destination original s.memory)
    (hPartial : Partial n source destination original i 0 s.memory) :
    ∃ final, execute transposeProgram (remaining*(13*n+7)+1) s = some final ∧ final.pc = 25 ∧
      FixedContext n destination final ∧ final.indices 16 = source+2*(n*n) ∧
      MemoryFrame n destination original final.memory ∧
      Partial n source destination original n 0 final.memory ∧
      (∀ r, 9 ≤ r → r ≠ 16 → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  induction remaining generalizing i s with
  | zero =>
    have hi : i = n := by omega
    obtain ⟨he,hh⟩ := outer_exit_execute s hpc (hRow.trans (hi.trans hFixed.dimension.symm))
    exact ⟨{s with pc := 25},by simpa only [Nat.zero_mul,Nat.zero_add] using he,rfl,
      fixed_with_pc n destination 25 s hFixed,by simpa only [hi] using hSource,
      hFrame,by simpa only [hi] using hPartial,(by intro r hr h16;rfl),(by intro r hr;rfl)⟩
  | succ remaining ih =>
    have hi : i < n := by omega
    have heReady := row_prepare_execute s hpc (by rw [hRow,hFixed.dimension];exact hi) hFixed.two
    have hSourceReady : (rowReady s).indices 16 = source+2*(n*i+0) := by
      simpa [rowReady] using hSource
    have hPointerReady : (rowReady s).indices 8 = destination+2*(n*0+i) := by
      simp [rowReady,hFixed.output,hRow]
    obtain ⟨finished,heInner,hpcInner,hFixedInner,hRowInner,hColumnInner,hSourceInner,
        hFrameInner,hPartialInner,hIndexInner,hRealInner⟩ :=
      inner_loop n source destination i n 0 original hi (by simp) hSeparate (rowReady s)
        rfl (fixed_rowReady n destination s hFixed) (by simpa [rowReady] using hRow)
        (by simp [rowReady]) hSourceReady hPointerReady hFrame hPartial
    let advanced : MachineState := {finished with
      pc := 6
      indices := Function.update finished.indices 1 (finished.indices 1+1)}
    have heAdvance : execute transposeProgram 2 finished = some advanced :=
      outer_increment_execute finished hpcInner hFixedInner.one
    have hFixedAdvanced : FixedContext n destination advanced := by
      rcases hFixedInner with ⟨h0,h4,h5,h6,h17,hz⟩
      constructor <;> simp_all [advanced]
    have hRowAdvanced : advanced.indices 1 = i+1 := by simp [advanced,hRowInner]
    have hSourceAdvanced : advanced.indices 16 = source+2*(n*(i+1)) := by
      simpa [advanced] using hSourceInner
    have hPartialAdvanced : Partial n source destination original (i+1) 0 advanced.memory := by
      intro r hr c hc hSeen
      exact hPartialInner r hr c hc (by omega)
    obtain ⟨final,heTail,hpcFinal,hFixedFinal,hSourceFinal,hFrameFinal,hPartialFinal,hIndexFinal,hRealFinal⟩ :=
      ih (i+1) (by omega) advanced rfl hFixedAdvanced hRowAdvanced hSourceAdvanced hFrameInner hPartialAdvanced
    have hTrace : execute transposeProgram ((remaining+1)*(13*n+7)+1) s = some final := by
      rw [show (remaining+1)*(13*n+7)+1 = 4+((13*n+1)+(2+(remaining*(13*n+7)+1))) by ring,
        execute_add,heReady,Option.bind_some,execute_add,heInner,Option.bind_some,
        execute_add,heAdvance,Option.bind_some,heTail]
    refine ⟨final,hTrace,hpcFinal,hFixedFinal,hSourceFinal,hFrameFinal,hPartialFinal,?_,?_⟩
    · intro r hr h16
      have hAdvanced : advanced.indices r = finished.indices r := by simp [advanced,show r ≠ 1 by omega]
      have hReady : (rowReady s).indices r = s.indices r := by
        simp [rowReady,show r ≠ 7 by omega,show r ≠ 8 by omega,show r ≠ 2 by omega]
      exact (hIndexFinal r hr h16).trans (hAdvanced.trans ((hIndexInner r hr h16).trans hReady))
    · intro r hr
      exact (hRealFinal r hr).trans (hRealInner r hr)

theorem transposeProgram_correct (n source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = n) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source) :
    ∃ final, execute transposeProgram (13*n*n+7*n+7) s = some final ∧ Halted transposeProgram final ∧
      final.pc = 25 ∧ readMatrix final.memory destination n = (readMatrix s.memory source n)ᴴ ∧
      MemoryFrame n destination s.memory final.memory ∧
      (∀ r, 9 ≤ r → r ≠ 16 → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  have hFixed : FixedContext n destination (ready s) := by
    constructor <;> simp [ready,hN,hDestination]
  obtain ⟨final,he,hpcFinal,hFixedFinal,hSourceFinal,hFrame,hPartial,hIndex,hReal⟩ :=
    outer_loop n source destination n 0 s.memory (by simp) hSeparate (ready s) rfl hFixed
      (by simp [ready]) (by simp [ready,hSource]) (by intro a ha;rfl)
      (by intro r hr c hc hSeen;omega)
  have hTrace : execute transposeProgram (13*n*n+7*n+7) s = some final := by
    rw [show 13*n*n+7*n+7 = 6+(n*(13*n+7)+1) by ring,execute_add,
      setup_execute s hpc,Option.bind_some,he]
  refine ⟨final,hTrace,?_,hpcFinal,?_,hFrame,?_,?_⟩
  · change transposeProgram[final.pc]? = some .halt
    rw [hpcFinal]
    rfl
  · ext r c
    exact hPartial c.val c.isLt r.val r.isLt (Or.inl c.isLt)
  · intro r hr h16
    exact (hIndex r hr h16).trans (by
      simp [ready,show r ≠ 1 by omega,show r ≠ 3 by omega,show r ≠ 4 by omega,
        show r ≠ 5 by omega,show r ≠ 6 by omega])
  · intro r hr
    exact (hReal r hr).trans (by simp [ready,show r ≠ 2 by omega])

theorem source_preserved (n source destination : ℕ) (original final : ℕ → ℝ)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source)
    (hFrame : MemoryFrame n destination original final) :
    readMatrix final source n = readMatrix original source n := by
  ext r c
  exact original_source_word n source destination r.val c.val original final r.isLt c.isLt hSeparate hFrame

theorem transposeProgram_in_caller (before after : Program) (stop : Instruction)
    (n source destination : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 0 = n) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination)
    (hSeparate : source+2*(n*n) ≤ destination ∨ destination+2*(n*n) ≤ source) :
    ∃ final, execute (embedProgram before transposeProgram after stop) (13*n*n+7*n+7) s = some final ∧
      (embedProgram before transposeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+25 ∧
      readMatrix final.memory destination n = (readMatrix s.memory source n)ᴴ ∧
      MemoryFrame n destination s.memory final.memory ∧
      (∀ r, 9 ≤ r → r ≠ 16 → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  let sourceState : MachineState := {s with pc := 0}
  obtain ⟨result,he,hh,hp,hw,hm,hi,hr⟩ :=
    transposeProgram_correct n source destination sourceState rfl hN hSource hDestination hSeparate
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before transposeProgram after stop
    (13*n*n+7*n+7) sourceState result he
  rw [hStart] at hTrace
  exact ⟨relocateState before.length result,hTrace,
    embedProgram_halt_target before transposeProgram after stop result hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLAMatrixConjugateTranspose
