module

public import SpectralRegularisation.Implementation.BrentKungBlockSetupWork
public import SpectralRegularisation.Implementation.BrentKungBlockProductWork

@[expose] public section

noncomputable section
namespace NLABrentKungBlockMemory
open DeterministicSpectralRegularisation Matrix
open NLAExternalUniformMatrixBackend NLABrentKungBlockSetup NLABrentKungBlockProgram
open NLARectangularTileGeometry NLAPaddedRectangularGather
open NLAMatrixMemoryRefinement

def readRect (memory : ℕ → ℝ) (base rows columns : ℕ) :
    Matrix (Fin rows) (Fin columns) ℂ :=
  fun i j => readCell memory base columns i.val j.val

theorem readMatrix_apply (memory : ℕ → ℝ) (base k : ℕ) (i j : Fin k) :
    readMatrix memory base k i j=readCell memory base k i.val j.val := by
  simp [readMatrix,NLAMatrixBlockGather.complexWord,readCell,NLARectangularTileGeometry.address,Nat.mul_comm]

theorem readRect_frame (before after : ℕ → ℝ) (base rows columns : ℕ)
    (hMemory : ∀ x, base ≤ x → x < base+2*rows*columns → after x=before x) :
    readRect after base rows columns=readRect before base rows columns := by
  ext i j
  have h0 := address_word_bounds base rows columns i.val j.val 0 i.isLt j.isLt (by decide)
  have h1 := address_word_bounds base rows columns i.val j.val 1 i.isLt j.isLt (by decide)
  simp only [readRect,readCell]
  rw [hMemory _ (by simpa using h0.1) (by simpa using h0.2),hMemory _ h1.1 h1.2]

theorem left_padded_cells (k e a chunk : ℕ) (s : MachineState)
    (hA : s.indices 15=a) (hRows : s.indices 20=k) (hCols : s.indices 21=e)
    (hRow : s.indices 22=0) (hColumn : s.indices 23=chunk*k) :
    (fun i j : Fin k => paddedCell s i.val j.val)=
      NLABrentKungBlockProduct.leftBlock (readRect s.memory a k e) chunk := by
  ext i j
  simp [paddedCell,hA,hRows,hCols,hRow,hColumn,i.isLt,NLABrentKungBlockProduct.leftBlock,readRect]

theorem right_padded_cells (k e b chunk : ℕ) (s : MachineState)
    (hB : s.indices 15=b) (hRows : s.indices 20=e) (hCols : s.indices 21=k)
    (hRow : s.indices 22=chunk*k) (hColumn : s.indices 23=0) :
    (fun i j : Fin k => paddedCell s i.val j.val)=
      NLABrentKungBlockProduct.rightBlock (readRect s.memory b e k) chunk := by
  ext i j
  simp [paddedCell,hB,hRows,hCols,hRow,hColumn,j.isLt,NLABrentKungBlockProduct.rightBlock,readRect]

theorem gathered_left (k e a left chunk : ℕ) (s final : MachineState)
    (hA : s.indices 15=a) (hRows : s.indices 20=k) (hCols : s.indices 21=e)
    (hRow : s.indices 22=0) (hColumn : s.indices 23=chunk*k)
    (hValues : ∀ i < k, ∀ j < k, readCell final.memory left k i j=paddedCell s i j) :
    readMatrix final.memory left k=
      NLABrentKungBlockProduct.leftBlock (readRect s.memory a k e) chunk := by
  rw [←left_padded_cells k e a chunk s hA hRows hCols hRow hColumn]
  ext i j
  rw [readMatrix_apply]
  exact hValues i.val i.isLt j.val j.isLt

theorem gathered_right (k e b right chunk : ℕ) (s final : MachineState)
    (hB : s.indices 15=b) (hRows : s.indices 20=e) (hCols : s.indices 21=k)
    (hRow : s.indices 22=chunk*k) (hColumn : s.indices 23=0)
    (hValues : ∀ i < k, ∀ j < k, readCell final.memory right k i j=paddedCell s i j) :
    readMatrix final.memory right k=
      NLABrentKungBlockProduct.rightBlock (readRect s.memory b e k) chunk := by
  rw [←right_padded_cells k e b chunk s hB hRows hCols hRow hColumn]
  ext i j
  rw [readMatrix_apply]
  exact hValues i.val i.isLt j.val j.isLt

theorem accumulated_matrix (before after : ℕ → ℝ) (k accumulator source : ℕ)
    (hWords : ∀ i < k*k,
      NLAToomWeightedAccumulate.complexWord after accumulator i=
        NLAToomWeightedAccumulate.complexWord before accumulator i+
        NLAToomWeightedAccumulate.complexWord before source i) :
    readMatrix after accumulator k=readMatrix before accumulator k+readMatrix before source k := by
  ext i j
  have hIndex := rowMajor_lt k i.val j.val i.isLt j.isLt
  simpa [readMatrix,Matrix.add_apply,NLAMatrixBlockGather.complexWord,
    NLAToomWeightedAccumulate.complexWord] using hWords (k*i.val+j.val) hIndex

theorem square_rawEnd (k arena : ℕ) :
    NLAMatrixRootSetup.rawEnd k (leftPointer k arena) (rightPointer k arena) (productPointer k arena)=
      arena+8*(k*k) := by
  have hLeft : leftPointer k arena+2*k*k=arena+4*(k*k) := by
    unfold leftPointer tileWords
    ring
  have hRight : rightPointer k arena+2*k*k=arena+6*(k*k) := by
    unfold rightPointer leftPointer tileWords
    ring
  have hProduct : productPointer k arena+2*k*k=arena+8*(k*k) := by
    unfold productPointer rightPointer leftPointer tileWords
    ring
  rw [NLAMatrixRootSetup.rawEnd,hLeft,hRight,hProduct]
  omega

theorem square_workspace_le (backend : UniformBackend) (k arena : ℕ) (hk : 0 < k) :
    NLAUniformMatrixRoot.workspaceEnd backend.radix backend.rank k
      (leftPointer k arena) (rightPointer k arena) (productPointer k arena) ≤ workspaceEnd backend k arena := by
  let q := backend.radix
  let R := backend.rank
  let N := q^(Nat.clog q k)
  have hq : 2 ≤ q := backend.radix_ge_two
  have hN : N ≤ q*k := by
    have h := (NLAFixedRankMatrixRecursion.paddedOrder_lt q k hq).le
    simpa [N,NLAFixedRankMatrixRecursion.paddedOrder,Nat.max_eq_right hk] using h
  have hNsq := Nat.mul_self_le_mul_self hN
  have hDepth : Nat.clog q k ≤ k :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by omega : 1 < q) : k < q^k).le
  have hSquare : 1 ≤ k*k := by nlinarith
  have hLinear : k ≤ k*k := by nlinarith
  have hTable := Nat.mul_le_mul_left (3*(R*q*q)) hSquare
  simp only [Nat.mul_one] at hTable
  have hStack : 16*N*N ≤ 16*q*q*(k*k) := by nlinarith only [hNsq]
  have hStackDepth : 3*Nat.clog q k ≤ 3*(k*k) := by omega
  unfold NLAUniformMatrixRoot.workspaceEnd
  rw [square_rawEnd]
  change arena+8*(k*k)+3*(R*q*q)+16*N*N+3*Nat.clog q k ≤ _
  calc
    _ ≤ arena+8*(k*k)+3*(R*q*q)*(k*k)+16*q*q*(k*k)+3*(k*k) := by omega
    _ = workspaceEnd backend k arena := by
      unfold workspaceEnd arenaCoefficient
      dsimp [q,R]
      ring

end NLABrentKungBlockMemory
