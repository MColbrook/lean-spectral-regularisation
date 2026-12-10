module

public import SpectralRegularisation.Implementation.RootSeedDualRowsLoopDataWork

@[expose] public section

/-! Actual quadratic row scaling by computed column squared norms.
The lower interface retains positivity of the actual source words; the
combined triangular constructor discharges it from the actual GS result. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLARootSeedDualRowsProgram NLARootSeedDualRowsState NLARootSeedDualRowsData
  NLARootSeedDualRowsLoopData
open NLAVectorSquaredSumProgram

structure Result (n source destination : ℕ) (initial final : MachineState) : Prop
    extends Fixed n source destination final where
  words : ∀ j,j < n → ∀ i,i < n → readComplex final.memory (destination+2*n*j) i =
    readComplex initial.memory (destination+2*n*j) i /
      ((value n 1 (source+2*n*j) initial.memory:ℝ):ℂ)
  memory : ∀ a,a < destination ∨ destination+2*n*n ≤ a → final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 94600 ∨ 94700 ≤ i) → final.indices i = initial.indices i
  reals : ∀ i,67 ≤ i → final.registers i = initial.registers i

theorem loop_remaining (remaining j n source destination : ℕ) (initial s : MachineState)
    (h : Invariant n source destination j initial s) (hCount : j+remaining = n)
    (hSeparate : source+2*(n*n) ≤ destination)
    (hPositive : ∀ k,k < n → 0 < value n 1 (source+2*n*k) initial.memory) :
    ∃ final,execute dualRowsProgram (remaining*(28*n+30)+1) s = some final ∧
      final.pc = address 7 ∧ Result n source destination initial final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j=n := by omega
    let final : MachineState := {s with pc:=address 7}
    refine ⟨final,?_,rfl,?_⟩
    · simpa [final,h.counter,h.count,hj] using guard_execution s h.pc
    · refine ⟨h.toFixed.transfer (fun _ _ => rfl),?_,?_,h.indices,h.reals⟩
      · simpa only [hj] using h.words
      · simpa only [hj] using h.memory
  | succ remaining ih =>
    have hj : j<n := by omega
    let entered : MachineState := {s with pc:=address 2}
    have hg : execute dualRowsProgram 1 s = some entered := by
      simpa [entered,h.counter,h.count,hj] using guard_execution s h.pc
    have hNorm : 0 < value n 1 (source+2*n*j) entered.memory := by
      change 0 < value n 1 (source+2*n*j) s.memory
      rw [current_norm n source destination j initial s h hj hSeparate]
      exact hPositive j hj
    rcases NLARootSeedDualRowsRound.row_correct n source destination j entered rfl
        (h.toFixed.pc_transfer _) h.counter hNorm with ⟨mid,he,hpc,hR⟩
    have hR' := round_initial_pc n source destination j s mid (address 2) hR
    have hi := round_invariant n source destination j initial s mid h hj hSeparate hR' hpc
    rcases ih (j+1) mid hi (by omega) with ⟨final,htail,hpcf,hw⟩
    have hpref := NLAScalarTrialSelector.execute_trans dualRowsProgram 1 (28*n+29) s entered mid hg he
    have hall := NLAScalarTrialSelector.execute_trans dualRowsProgram (1+(28*n+29))
      (remaining*(28*n+30)+1) s mid final hpref htail
    have ht : 1+(28*n+29)+(remaining*(28*n+30)+1) = (remaining+1)*(28*n+30)+1 := by ring
    rw [ht] at hall
    exact ⟨final,hall,hpcf,hw⟩

theorem dualRowsProgram_correct (n source destination : ℕ) (initial : MachineState)
    (hp : initial.pc = 0) (hn : initial.indices 94620 = n)
    (hs : initial.indices 94621 = source) (hd : initial.indices 94622 = destination)
    (hSeparate : source+2*(n*n) ≤ destination)
    (hPositive : ∀ j,j < n → 0 < value n 1 (source+2*n*j) initial.memory) :
    ∃ final,execute dualRowsProgram (n*(28*n+30)+7) initial = some final ∧
      Halted dualRowsProgram final ∧ final.pc = address 7 ∧ Result n source destination initial final := by
  let saved := run initialAssignments initial
  let ready := callResult 0 1 saved
  have hSame : {initial with pc:=0} = initial := by cases initial;simp_all
  have hInit := program_correct initialAssignments initial hp
  have hLen : initialAssignments.length = 5 := by decide
  have hCall : execute dualRowsProgram 6 initial = some ready :=
    execute_call 0 1 (program initialAssignments) (by decide) rfl initial saved
      (by simpa [address] using hp) 5 (by simpa only [hSame,hLen] using hInit.1) hInit.2.1
  have hi := initial_invariant n source destination initial hn hs hd
  rcases loop_remaining n 0 n source destination initial ready hi (by omega) hSeparate hPositive with
    ⟨final,he,hpc,hw⟩
  have hall := NLAScalarTrialSelector.execute_trans dualRowsProgram 6 (n*(28*n+30)+1) initial ready final hCall he
  have ht : 6+(n*(28*n+30)+1) = n*(28*n+30)+7 := by omega
  rw [ht] at hall
  exact ⟨final,hall,program_halted final hpc,hpc,hw⟩

end NLARootSeedDualRowsRoot
end
