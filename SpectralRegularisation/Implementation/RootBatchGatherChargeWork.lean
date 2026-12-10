module

public import SpectralRegularisation.Implementation.RootBatchDispatchWork

@[expose] public section

/-! Attributed adaptation of countedLoop_execution_at from
DeterministicSpectralRegularisation (RelocateWork). The numerical induction
charges only the increase of a supplied cumulative bound at each step. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

theorem counted_by_cost (p : Program) (counter limit one header body exit N : ℕ) (credit : ℕ→ℕ)
    (hdifferentLimit : counter ≠ limit) (hdifferentOne : counter ≠ one)
    (hguard : p[header]? = some (.indexBranchLT counter limit body exit))
    (Inv : ℕ → MachineState → Prop)
    (hbody : ∀ (j : ℕ) (s : MachineState), j < N → s.pc = header →
      s.indices counter = j → s.indices limit = N → s.indices one = 1 → Inv j s →
      ∃ (t : ℕ) (s' : MachineState),
        execute p t {s with pc := body} = some s' ∧ credit j+t+2 ≤ credit (j+1) ∧
        p[s'.pc]? = some (.indexAdd counter counter one header) ∧
        s'.indices counter = j ∧ s'.indices limit = N ∧ s'.indices one = 1 ∧
        Inv (j + 1) (countedLoopBump s' counter one header))
    (remaining j : ℕ) (s : MachineState) (hcount : j + remaining = N)
    (hpc : s.pc = header) (hj : s.indices counter = j)
    (hN : s.indices limit = N) (h1 : s.indices one = 1) (hInv : Inv j s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute p t s = some s' ∧ s'.pc = exit ∧ s'.indices counter = N ∧
      s'.indices limit = N ∧ s'.indices one = 1 ∧
      Inv N {s' with pc := header} ∧ credit j+t ≤ credit N+1 := by
  induction remaining generalizing j s with
  | zero =>
    have hjN : j = N := by omega
    rw [hjN] at hj hInv
    let final : MachineState := {s with pc := exit}
    refine ⟨1, final, ?_, rfl, hj, hN, h1, ?_, by rw [hjN]⟩
    · simp [execute, step, hpc, hguard, hj, hN, final]
    · have hback : {final with pc := header} = s := by
        cases s
        simp_all [final]
      rw [hback]
      exact hInv
  | succ remaining ih =>
    have hjlt : j < N := by omega
    obtain ⟨tb, sb, heBody, hcBody, hatBody, hjBody, hnBody, h1Body, hInvBody⟩ :=
      hbody j s hjlt hpc hj hN h1 hInv
    have heGuard : execute p 1 s = some {s with pc := body} := by
      simp [execute, step, hpc, hguard, hj, hN, hjlt]
    have heIncrement : execute p 1 sb = some (countedLoopBump sb counter one header) := by
      simp [execute, step, hatBody, countedLoopBump]
    let next := countedLoopBump sb counter one header
    have hnextCounter : next.indices counter = j + 1 := by
      simp [next, countedLoopBump, hjBody, h1Body]
    have hnextLimit : next.indices limit = N := by
      simpa [next, countedLoopBump, Ne.symm hdifferentLimit] using hnBody
    have hnextOne : next.indices one = 1 := by
      simpa [next, countedLoopBump, Ne.symm hdifferentOne] using h1Body
    obtain ⟨t, s', he, hp, hc, hn, ho, hi, hcost⟩ := ih (j + 1) next (by omega) rfl
      hnextCounter hnextLimit hnextOne hInvBody
    refine ⟨1 + tb + 1 + t, s', ?_, hp, hc, hn, ho, hi, ?_⟩
    · rw [execute_add, execute_add, execute_add, heGuard]
      simpa [heBody, heIncrement] using he
    · omega

end NLARootBatch.Gather
end
