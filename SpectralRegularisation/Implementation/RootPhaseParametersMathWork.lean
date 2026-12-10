module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! Exact integer definitions of the manuscript's rational-power phase
parameters. These mathematical specifications are never machine inputs;
the actual producer computes their values by natural powers/comparisons. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParameters
open DeterministicSpectralRegularisation

def phaseM (n depth : ℕ) : ℕ :=
  if depth=0 then Nat.findGreatest (fun j=>j^1000 ≤ n^947) n
  else if depth=1 then Nat.findGreatest (fun j=>j^50 ≤ n^39) n
  else 1

theorem exists_ceiling_bound (n : ℕ) : ∃ j : ℕ,n^25 ≤ (j+1)^144 := by
  refine ⟨n,?_⟩
  exact (pow_le_pow_left₀ (Nat.zero_le n) (Nat.le_succ n) 25).trans
    (pow_le_pow_right₀ (by omega : 1 ≤ n+1) (by decide : 25 ≤ 144))

def phaseK (n : ℕ) : ℕ := Nat.find (exists_ceiling_bound n)+1

theorem phaseK_positive (n : ℕ) : 1 ≤ phaseK n := by unfold phaseK;omega

theorem phaseK_feasible (n : ℕ) : n^25 ≤ (phaseK n)^144 := Nat.find_spec (exists_ceiling_bound n)

theorem phaseK_minimal (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j < phaseK n) : j^144 < n^25 := by
  by_cases hz : j=0
  · subst j
    simpa using (pow_pos (by omega : 0<n) 25)
  · have hCount : j-1 < Nat.find (exists_ceiling_bound n) := by unfold phaseK at hj;omega
    have h:=Nat.find_min (exists_ceiling_bound n) hCount
    rw [show j-1+1=j by omega] at h
    exact lt_of_not_ge h

theorem phaseK_least (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : n^25 ≤ j^144) : phaseK n ≤ j := by
  by_contra h
  exact (not_lt_of_ge hj) (phaseK_minimal n hn j (by omega))

theorem phaseK_upper (n : ℕ) (hn : 1 ≤ n) : phaseK n ≤ n :=
  phaseK_least n hn n (pow_le_pow_right₀ hn (by decide : 25 ≤ 144))

theorem floor_properties (n u v : ℕ) (hn : 2 ≤ n) (huv : u < v) :
    let m:=Nat.findGreatest (fun j=>j^v ≤ n^u) n
    1 ≤ m ∧ m ≤ n ∧ m^v ≤ n^u ∧ n^u < (m+1)^v ∧
      ∀ j : ℕ,j^v ≤ n^u → j ≤ m := by
  let P : ℕ → Prop := fun j=>j^v ≤ n^u
  have hN1 : 1 ≤ n := by omega
  have hOne : P 1 := by simpa only [P,one_pow] using (one_le_pow₀ hN1 : 1 ≤ n^u)
  have hStrict : n^u < n^v := pow_lt_pow_right₀ (by omega : 1 < n) huv
  have hAll (j : ℕ) (hj : P j) : j ≤ n := by
    by_contra h
    have hPower : n^v ≤ j^v := pow_le_pow_left₀ (Nat.zero_le n) (by omega : n ≤ j) v
    exact (not_lt_of_ge hj) (hStrict.trans_le hPower)
  have hMax (j : ℕ) (hj : P j) : j ≤ Nat.findGreatest P n := Nat.le_findGreatest (hAll j hj) hj
  have hFeasible : P (Nat.findGreatest P n) := Nat.findGreatest_spec (by omega : 1 ≤ n) hOne
  have hUpper : n^u < (Nat.findGreatest P n+1)^v := by
    by_contra h
    have h:=hMax (Nat.findGreatest P n+1) (Nat.le_of_not_gt h)
    omega
  exact ⟨Nat.le_findGreatest (by omega) hOne,Nat.findGreatest_le n,hFeasible,hUpper,hMax⟩

theorem phaseM_zero_spec (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ phaseM n 0 ∧ phaseM n 0 ≤ n ∧ (phaseM n 0)^1000 ≤ n^947 ∧
      n^947 < (phaseM n 0+1)^1000 ∧ ∀ j : ℕ,j^1000 ≤ n^947 → j ≤ phaseM n 0 := by
  exact floor_properties n 947 1000 hn (by decide)

theorem phaseM_one_spec (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ phaseM n 1 ∧ phaseM n 1 ≤ n ∧ (phaseM n 1)^50 ≤ n^39 ∧
      n^39 < (phaseM n 1+1)^50 ∧ ∀ j : ℕ,j^50 ≤ n^39 → j ≤ phaseM n 1 := by
  exact floor_properties n 39 50 hn (by decide)

theorem phaseM_terminal (n depth : ℕ) (hd : 2 ≤ depth) : phaseM n depth=1 := by
  simp [phaseM,show depth≠0 by omega,show depth≠1 by omega]

theorem phaseM_bounds (n depth : ℕ) (hn : 2 ≤ n) : 1 ≤ phaseM n depth ∧ phaseM n depth ≤ n := by
  by_cases h0 : depth=0
  · subst depth;exact ⟨(phaseM_zero_spec n hn).1,(phaseM_zero_spec n hn).2.1⟩
  by_cases h1 : depth=1
  · subst depth;exact ⟨(phaseM_one_spec n hn).1,(phaseM_one_spec n hn).2.1⟩
  rw [phaseM_terminal n depth (by omega)]
  exact ⟨le_rfl,by omega⟩

end NLARootPhaseParameters
end
