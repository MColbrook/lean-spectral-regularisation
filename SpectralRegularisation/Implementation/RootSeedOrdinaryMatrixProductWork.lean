module

public import SpectralRegularisation.Implementation.OrdinaryRectangularProductRootWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! Matrix meaning for the existing direct cubic ordinary-word product.
The fixed kernel and all its arithmetic, memory and execution proofs are
reused without alteration or repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOrdinaryMatrixProduct
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLAOrdinaryRectangularProductProgram
  NLAOrdinaryRectangularProductWords

theorem entryValue_square (n left right : ℕ) (memory : ℕ → ℝ) (i j : Fin n) :
    entryValue memory n n left right i.val j.val =
      (readMatrix memory left n*readMatrix memory right n) i j := by
  unfold entryValue
  rw [Finset.sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp [readMatrix,readComplex,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem matrix_of_product_words (n left right output : ℕ) (initial final : ℕ → ℝ)
    (hWords : ∀ i,i < n → ∀ j,j < n →
      readComplex final output (i*n+j) = entryValue initial n n left right i j) :
    readMatrix final output n = readMatrix initial left n*readMatrix initial right n := by
  ext i j
  have hw := hWords i.val i.is_lt j.val j.is_lt
  rw [entryValue_square n left right initial i j] at hw
  simpa only [readMatrix,readComplex,NLAMatrixBlockGather.complexWord,Nat.mul_comm] using hw

theorem squareClock_le (n : ℕ) : clock n n ≤ 50*(n+1)^3 := by
  calc
    clock n n ≤ 50*(n+1)*(n+1)^2 := clock_schoolbook n n
    _ = 50*(n+1)^3 := by ring

theorem squareProgram_correct (n left right output : ℕ) (initial : MachineState)
    (hp : initial.pc = 0) (hN : initial.indices 47000 = n) (hN' : initial.indices 47001 = n)
    (hL : initial.indices 47002 = left) (hR : initial.indices 47003 = right)
    (hO : initial.indices 47004 = output)
    (hLS : left+2*(n*n) ≤ output) (hRS : right+2*(n*n) ≤ output) :
    ∃ final,execute matrixProgram (clock n n) initial = some final ∧ Halted matrixProgram final ∧
      final.pc = address 9 ∧ final.indices 0 = n ∧ final.indices 15 = output ∧
      final.indices 16 = output+2*(n*n) ∧
      readMatrix final.memory output n = readMatrix initial.memory left n*readMatrix initial.memory right n ∧
      (∀ a,a < output ∨ output+2*(n*n) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i,47200 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i = initial.registers i) := by
  rcases NLAOrdinaryRectangularProductRoot.matrixProgram_correct n n left right output initial hp
      hN hN' hL hR hO (by simpa [Nat.mul_assoc] using hLS) (by simpa [Nat.mul_assoc] using hRS) with
    ⟨final,he,hh,hpc,h0,h1,h15,h16,h17,hWords,hMemory,hIndices,hReals⟩
  exact ⟨final,he,hh,hpc,h0,h15,by simpa [Nat.mul_assoc] using h16,
    matrix_of_product_words n left right output initial.memory final.memory hWords,
    by simpa only [Nat.mul_assoc] using hMemory,hIndices,hReals⟩

theorem squareProgram_in_caller (before after : Program) (stop : Instruction)
    (n left right output : ℕ) (initial : MachineState)
    (hp : initial.pc = before.length) (hN : initial.indices 47000 = n) (hN' : initial.indices 47001 = n)
    (hL : initial.indices 47002 = left) (hR : initial.indices 47003 = right)
    (hO : initial.indices 47004 = output)
    (hLS : left+2*(n*n) ≤ output) (hRS : right+2*(n*n) ≤ output) :
    ∃ final,execute (embedProgram before matrixProgram after stop) (clock n n) initial = some final ∧
      (embedProgram before matrixProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address 9 ∧ final.indices 0 = n ∧ final.indices 15 = output ∧
      final.indices 16 = output+2*(n*n) ∧
      readMatrix final.memory output n = readMatrix initial.memory left n*readMatrix initial.memory right n ∧
      (∀ a,a < output ∨ output+2*(n*n) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i,47200 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i = initial.registers i) := by
  let start : MachineState := {initial with pc:=0}
  rcases squareProgram_correct n left right output start rfl hN hN' hL hR hO hLS hRS with
    ⟨final,he,hh,hpc,h0,h15,h16,hMeaning,hMemory,hIndices,hReals⟩
  have hStart : relocateState before.length start = initial := by
    change {initial with pc:=before.length+0} = initial
    rw [Nat.add_zero,←hp]
  have hRun := embedProgram_execute before matrixProgram after stop (clock n n) start final he
  rw [hStart] at hRun
  exact ⟨relocateState before.length final,hRun,embedProgram_halt_target before matrixProgram after stop final hh,
    congrArg (before.length+·) hpc,h0,h15,h16,hMeaning,hMemory,hIndices,hReals⟩

end NLARootSeedOrdinaryMatrixProduct
end
