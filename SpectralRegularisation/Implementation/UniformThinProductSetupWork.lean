module

public import SpectralRegularisation.Implementation.UniformThinProductProgramWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformThinProductProgram

def freshBase (n w a b out : ℕ) : ℕ := max (max (a+2*n*w) (b+2*w*n)) (out+2*n*n)
def paddedOrder (n w : ℕ) : ℕ := NLAThinProductBlocking.blockCount n w*w
def tileA (n w a b out : ℕ) : ℕ := freshBase n w a b out+2*(paddedOrder n w)*(paddedOrder n w)+2*paddedOrder n w
def tileB (n w a b out : ℕ) : ℕ := tileA n w a b out+2*w*w
def tileC (n w a b out : ℕ) : ℕ := tileB n w a b out+2*w*w

structure RawInputs (n w a b out : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 1600 = n
  w_eq : s.indices 1601 = w
  left_eq : s.indices 1602 = a
  right_eq : s.indices 1603 = b
  output_eq : s.indices 1604 = out

structure Caches (n w a b out : ℕ) (s : MachineState) : Prop extends RawInputs n w a b out s where
  fresh : s.indices 1605 = freshBase n w a b out
  leftTile : s.indices 1607 = tileA n w a b out
  rightTile : s.indices 1608 = tileB n w a b out
  outputTile : s.indices 1609 = tileC n w a b out
  capacity : s.indices 1610 = paddedOrder n w
  count : s.indices 1611 = NLAThinProductBlocking.blockCount n w
  one : s.indices 1612 = 1
  zero : s.indices 1617 = 0

theorem RawInputs.transfer {n w a b out : ℕ} {s t : MachineState} (h : RawInputs n w a b out s)
    (hi : ∀ i, 1600 ≤ i → i ≤ 1604 → t.indices i = s.indices i) : RawInputs n w a b out t := by
  exact ⟨(hi 1600 (by decide) (by decide)).trans h.n_eq,(hi 1601 (by decide) (by decide)).trans h.w_eq,
    (hi 1602 (by decide) (by decide)).trans h.left_eq,(hi 1603 (by decide) (by decide)).trans h.right_eq,
    (hi 1604 (by decide) (by decide)).trans h.output_eq⟩

def allocationSources : List Program := [program allocationArguments,
  NLAMatrixRootSetup.maximumProgram 1057,NLAMatrixRootSetup.maximumProgram 1058]

/-- All three raw array ends and their maximum are actually computed. -/
theorem allocation_trace (n w a b out : ℕ) (s : MachineState) (h : RawInputs n w a b out s)
    (hz : s.indices 1617 = 0) :
    ∃ ticks final, ChainExecution allocationSources s ticks final ∧ ticks ≤ 16 ∧
      RawInputs n w a b out final ∧ final.indices 1056 = freshBase n w a b out ∧ final.indices 1617 = 0 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) := by
  let args := run allocationArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct allocationArguments {s with pc := 0} rfl
  have hValues : args.indices 1056 = a+2*n*w ∧ args.indices 1057 = b+2*w*n ∧
      args.indices 1058 = out+2*n*n ∧ args.indices 1059 = 0 := by
    simp [args,allocationArguments,run,applyAssignment,value,destination,h.n_eq,h.w_eq,h.left_eq,h.right_eq,
      h.output_eq,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have argsFrame (i : ℕ) (hi : i ∉ [1059,1620,1621,1056,1057,1058]) : args.indices i = s.indices i := by
    apply run_index_outside
    simp_all [allocationArguments,destination]
  obtain ⟨tAB,heAB,htAB,hhAB⟩ := NLAMatrixRootSetup.maximumProgram_correct 1057 {args with pc := 0} rfl hValues.2.2.2
  let ab := NLAMatrixRootSetup.maximumReady {args with pc := 0} 1057
  have hABZero : ab.indices 1059 = 0 := by simpa [ab,NLAMatrixRootSetup.maximumReady] using hValues.2.2.2
  obtain ⟨tAll,heAll,htAll,hhAll⟩ := NLAMatrixRootSetup.maximumProgram_correct 1058 {ab with pc := 0} rfl hABZero
  let final := NLAMatrixRootSetup.maximumReady {ab with pc := 0} 1058
  have hFinalValue : final.indices 1056 = freshBase n w a b out := by
    simp [final,ab,NLAMatrixRootSetup.maximumReady,hValues.1,hValues.2.1,hValues.2.2.1,freshBase,Nat.mul_comm]
  have hLow (i : ℕ) (hi : 1600 ≤ i) (hi' : i ≤ 1604) : final.indices i = s.indices i := by
    have hArg := argsFrame i (by simp;omega)
    simpa [final,ab,NLAMatrixRootSetup.maximumReady,show i ≠ 1056 by omega] using hArg
  have hFinalZero : final.indices 1617 = 0 := by
    have hArg := argsFrame 1617 (by decide)
    simpa [final,ab,NLAMatrixRootSetup.maximumReady,hArg] using hz
  have hTail := ChainExecution.cons (NLAMatrixRootSetup.maximumProgram 1058) [] ab final final tAll 0 heAll hhAll (ChainExecution.nil final)
  have hMiddle := ChainExecution.cons (NLAMatrixRootSetup.maximumProgram 1057) _ args ab final tAB _ heAB hhAB hTail
  have hTrace := ChainExecution.cons (program allocationArguments) _ s args final 9 _ heArgs hhArgs hMiddle
  refine ⟨9+1+(tAB+1+(tAll+1+0)),final,hTrace,by omega,h.transfer hLow,hFinalValue,hFinalZero,?_,?_,?_⟩
  · change args.memory = s.memory
    exact run_memory _ _
  · change args.registers = s.registers
    exact run_reals _ _
  · intro i hi
    have hArg := argsFrame i (by simp;omega)
    simpa [final,ab,NLAMatrixRootSetup.maximumReady,show i ≠ 1056 by omega] using hArg

end NLAUniformThinProductSetup
