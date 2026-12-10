module

public import SpectralRegularisation.Implementation.DiagonalProductRowsWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductOuter
open DeterministicSpectralRegularisation NLADiagonalProductProgram
  NLADiagonalProductInner NLADiagonalProductRows

theorem row_body (n a b output row : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hp : s.pc = 6) (hRow : row < n) (h : OuterInvariant n a b output original row s)
    (hA : output+2*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n ≤ b ∨ b+2*n*n ≤ output) :
    ∃ ticks result, execute diagonalProgram ticks s = some result ∧ ticks ≤ 18*n+13 ∧
      result.pc = 36 ∧ result.indices 2014 = row ∧ result.indices 2000 = n ∧
      result.indices 2011 = 1 ∧ OuterInvariant n a b output original (row+1)
        (countedLoopBump result 2014 2011 5) := by
  obtain ⟨t,final,he,hpc,hInner,ht⟩ := inner_loop n a b output row (output+2*row) s.memory
    (rowReady s) rfl (rowReady_invariant n a b output row (output+2*row) s h.toFixed)
  have hFixed : Fixed n a b output row (output+2*row) final :=
    ⟨hInner.n_eq,hInner.a_eq,hInner.b_eq,hInner.output_eq,hInner.one,hInner.two,
      hInner.stride,hInner.row_eq,hInner.pointer_eq⟩
  have hFinalMemory : final.memory = s.memory := hInner.memory_eq
  have hFinal : OuterInvariant n a b output original row final :=
    ⟨hFixed,hFinalMemory.trans h.memory_eq⟩
  have hAcc : accumulator final = dotPrefix original a b n row n := by
    calc
      _ = dotPrefix s.memory a b n row n := hInner.accumulator_eq
      _ = _ := by
        rw [h.memory_eq]
        exact dotPrefix_memory_frame n a b output (2*row) row n original
          (outputWord original a b n) (by omega) hRow (by omega) hA hB
  have hStore := stored_fixed n a b output row (output+2*row) final hFixed
  refine ⟨8+(t+4),stored final,?_,by omega,rfl,hStore.row_eq,hStore.n_eq,hStore.one,
    stored_outer_invariant n a b output row original final hFinal hAcc⟩
  rw [execute_add,rowReady_execute n a b output row (output+2*row) s hp h.toFixed,
    Option.bind_some,execute_add,he,Option.bind_some,stored_execute final hpc hFixed.one]

theorem outer_loop (n a b output : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hp : s.pc = 5) (h : OuterInvariant n a b output original 0 s)
    (hA : output+2*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n ≤ b ∨ b+2*n*n ≤ output) :
    ∃ ticks final, execute diagonalProgram ticks s = some final ∧ final.pc = 37 ∧
      OuterInvariant n a b output original n {final with pc := 5} ∧
      ticks ≤ n*(18*n+15)+1 := by
  have hBody (j : ℕ) (state : MachineState) (hj : j < n) (hpc : state.pc = 5)
      (hCounter : state.indices 2014 = j) (hLimit : state.indices 2000 = n)
      (hOne : state.indices 2011 = 1) (hInv : OuterInvariant n a b output original j state) :
      ∃ t result, execute diagonalProgram t {state with pc := 6} = some result ∧ t ≤ 18*n+13 ∧
        result.pc = 36 ∧ result.indices 2014 = j ∧ result.indices 2000 = n ∧
        result.indices 2011 = 1 ∧ OuterInvariant n a b output original (j+1)
          (countedLoopBump result 2014 2011 5) := by
    have hInv' : OuterInvariant n a b output original j {state with pc := 6} :=
      ⟨⟨hInv.n_eq,hInv.a_eq,hInv.b_eq,hInv.output_eq,hInv.one,hInv.two,hInv.stride,
        hInv.row_eq,hInv.pointer_eq⟩,hInv.memory_eq⟩
    exact row_body n a b output j original {state with pc := 6} rfl hj hInv' hA hB
  obtain ⟨t,final,he,hpc,hCounter,hLimit,hOne,hFinal,ht⟩ :=
    countedLoop_execution diagonalProgram 2014 2000 2011 5 6 36 37 n (18*n+13)
      (by decide) (by decide) (by rfl) (by rfl)
      (OuterInvariant n a b output original) hBody n 0 s (by omega)
      hp h.row_eq h.n_eq h.one h
  exact ⟨t,final,he,hpc,hFinal,by nlinarith only [ht]⟩

end NLADiagonalProductOuter
