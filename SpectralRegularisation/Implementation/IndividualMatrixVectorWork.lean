module

public import SpectralRegularisation.Implementation.OrdinaryRectangularProductRootWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! Attributed vector meaning for the unchanged ordinary square-left
rectangular kernel, using one output column. Existing dot/matrix arithmetic
and execution proofs receive zero repeated credit. No allocator is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualMatrixVector
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLAOrdinaryRectangularProductProgram
  NLAOrdinaryRectangularProductWords

def readVector (n : ℕ) (memory : ℕ → ℝ) (base : ℕ) : Fin n → ℂ :=
  fun i=>readComplex memory base i.val

theorem entryValue_column (n matrix vector : ℕ) (memory : ℕ → ℝ) (i : Fin n) :
    entryValue memory 1 n matrix vector i.val 0=
      (readMatrix memory matrix n *ᵥ readVector n memory vector) i := by
  unfold entryValue
  simp only [Finset.sum_range,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  simp [readVector,readMatrix,readComplex,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem column_clock (n : ℕ) : clock 1 n=19+n*(18*n+32) ∧
    clock 1 n ≤ 70*(n+1)^2 := by
  constructor
  · unfold clock
    ring
  · unfold clock
    nlinarith only [Nat.zero_le n,Nat.zero_le (n*n)]

theorem transposed_column_row {n : ℕ} (A : CMatrix n) (v : Fin n → ℂ) :
    A.transpose *ᵥ v=v ᵥ* A := by
  ext i
  simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.transpose_apply,mul_comm]

theorem columnProgram_correct (n matrix vector output : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hn : initial.indices 47000=n) (hOne : initial.indices 47001=1)
    (hM : initial.indices 47002=matrix) (hV : initial.indices 47003=vector)
    (hO : initial.indices 47004=output)
    (hMS : matrix+2*(n*n) ≤ output) (hVS : vector+2*n ≤ output) :
    ∃ final,execute matrixProgram (clock 1 n) initial=some final ∧ Halted matrixProgram final ∧
      final.pc=address 9 ∧ final.indices 0=n ∧ final.indices 1=1 ∧
      final.indices 15=output ∧ final.indices 16=output+2*n ∧
      readVector n final.memory output=
        readMatrix initial.memory matrix n *ᵥ readVector n initial.memory vector ∧
      (∀ a,a < output ∨ output+2*n ≤ a → final.memory a=initial.memory a) ∧
      (∀ i,47200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨final,he,hh,hpc,h0,h1,h15,h16,h17,hWords,hMemory,hIndices,hReals⟩:=
    NLAOrdinaryRectangularProductRoot.matrixProgram_correct 1 n matrix vector output initial hp hn hOne
      hM hV hO (by simpa only [Nat.mul_assoc] using hMS) (by simpa using hVS)
  refine ⟨final,he,hh,hpc,h0,h1,h15,by simpa using h16,?_,by simpa using hMemory,hIndices,hReals⟩
  funext i
  have hw:=hWords i.val i.is_lt 0 (by decide)
  rw [entryValue_column n matrix vector initial.memory i] at hw
  simpa only [readVector,Nat.mul_one,Nat.add_zero] using hw

theorem columnProgram_in_caller (before after : Program) (stop : Instruction)
    (n matrix vector output : ℕ) (initial : MachineState)
    (hp : initial.pc=before.length) (hn : initial.indices 47000=n) (hOne : initial.indices 47001=1)
    (hM : initial.indices 47002=matrix) (hV : initial.indices 47003=vector)
    (hO : initial.indices 47004=output)
    (hMS : matrix+2*(n*n) ≤ output) (hVS : vector+2*n ≤ output) :
    ∃ final,execute (embedProgram before matrixProgram after stop) (clock 1 n) initial=some final ∧
      (embedProgram before matrixProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 9 ∧ final.indices 0=n ∧ final.indices 1=1 ∧
      final.indices 15=output ∧ final.indices 16=output+2*n ∧
      readVector n final.memory output=
        readMatrix initial.memory matrix n *ᵥ readVector n initial.memory vector ∧
      (∀ a,a < output ∨ output+2*n ≤ a → final.memory a=initial.memory a) ∧
      (∀ i,47200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i=initial.registers i) := by
  let start : MachineState:={initial with pc:=0}
  obtain ⟨final,he,hh,hpc,h0,h1,h15,h16,hMeaning,hMemory,hIndices,hReals⟩:=
    columnProgram_correct n matrix vector output start rfl hn hOne hM hV hO hMS hVS
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute before matrixProgram after stop (clock 1 n) start final he
  rw [hStart] at hRun
  exact ⟨relocateState before.length final,hRun,embedProgram_halt_target before matrixProgram after stop final hh,
    congrArg (before.length+·) hpc,h0,h1,h15,h16,hMeaning,hMemory,hIndices,hReals⟩

end NLAIndividualMatrixVector
end
