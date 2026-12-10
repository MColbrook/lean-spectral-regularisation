module

public import SpectralRegularisation.Implementation.ThinProductBlockingWork

@[expose] public section

noncomputable section
namespace NLANaturalTileCover
open DeterministicSpectralRegularisation NLAThinProductBlocking

/-! Dynamic-width covering uses only Nat addition, comparison and literals.
There is no index division or prepared block-count/padded-size input. -/

def coverProgram : Program := [
  .indexLiteral 1610 0 1,.indexLiteral 1611 0 2,.indexLiteral 1612 1 3,
  .indexBranchLT 1610 1600 4 6,.indexAdd 1610 1610 1601 5,
  .indexAdd 1611 1611 1612 3,.halt]

def loopState (s : MachineState) (w j : ℕ) : MachineState :=
  {s with pc := 3,indices := Function.update (Function.update (Function.update s.indices
    1610 (j*w)) 1611 j) 1612 1}

theorem coverProgram_length : coverProgram.length = 7 := rfl

theorem before_cover (n w j : ℕ) (hw : 0 < w) (hj : j < blockCount n w) : j*w < n := by
  have hWidth := blockCount_width_lt n w hw
  have hMul := Nat.mul_le_mul_right w (show j+1 ≤ blockCount n w by omega)
  nlinarith only [hWidth,hMul]

theorem setup_execute (w : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute coverProgram 3 s = some (loopState s w 0) := by
  simp [execute,step,coverProgram,hpc,loopState]

theorem loop_execute (n w remaining j : ℕ) (hw : 0 < w) (s : MachineState)
    (hN : s.indices 1600 = n) (hW : s.indices 1601 = w) (hCount : j+remaining = blockCount n w) :
    execute coverProgram (3*remaining+1) (loopState s w j) =
      some {loopState s w (blockCount n w) with pc := 6} := by
  induction remaining generalizing j with
  | zero =>
      have hJ : j = blockCount n w := by omega
      have hCover := blockCount_cover n w hw
      subst j
      simp [execute,step,coverProgram,loopState,hN,show ¬blockCount n w*w < n by omega]
  | succ remaining ih =>
      have hJ : j < blockCount n w := by omega
      have hBelow := before_cover n w j hw hJ
      have hBody : execute coverProgram 3 (loopState s w j) = some (loopState s w (j+1)) := by
        simp [execute,step,coverProgram,loopState,hN,hW,hBelow,Nat.add_mul]
        funext i
        by_cases h0 : i = 1610 <;> by_cases h1 : i = 1611 <;> by_cases h2 : i = 1612 <;> simp_all
      rw [show 3*(remaining+1)+1 = 3+(3*remaining+1) by omega,execute_add,hBody,Option.bind_some]
      exact ih (j+1) (by omega)

/-- The actual seven-entry routine computes the least covering multiple and
its count from ordinary n/w input registers, including n=0. -/
theorem coverProgram_correct (n w : ℕ) (hw : 0 < w) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1600 = n) (hW : s.indices 1601 = w) :
    ∃ final, execute coverProgram (3*blockCount n w+4) s = some final ∧ Halted coverProgram final ∧
      final.pc = 6 ∧ final.indices 1610 = blockCount n w*w ∧ final.indices 1611 = blockCount n w ∧
      n ≤ final.indices 1610 ∧ final.indices 1610 < n+w ∧
      (∀ j, n ≤ j*w → final.indices 1611 ≤ j ∧ final.indices 1610 ≤ j*w) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → final.indices i = s.indices i) := by
  let final : MachineState := {loopState s w (blockCount n w) with pc := 6}
  have hLoop := loop_execute n w (blockCount n w) 0 hw s hN hW (by omega)
  refine ⟨final,?_,rfl,rfl,by simp [final,loopState],by simp [final,loopState],?_,?_,?_,rfl,rfl,?_⟩
  · rw [show 3*blockCount n w+4 = 3+(3*blockCount n w+1) by omega,
      execute_add,setup_execute w s hpc,Option.bind_some]
    exact hLoop
  · simpa [final,loopState] using blockCount_cover n w hw
  · simpa [final,loopState] using blockCount_width_lt n w hw
  · intro j hj
    have hCount : blockCount n w ≤ j := by
      by_contra hNot
      have hBelow := before_cover n w j hw (by omega)
      omega
    exact ⟨by simpa [final,loopState] using hCount,
      by simpa [final,loopState] using Nat.mul_le_mul_right w hCount⟩
  · intro i hi hj hk
    simp [final,loopState,hi,hj,hk]

end NLANaturalTileCover
