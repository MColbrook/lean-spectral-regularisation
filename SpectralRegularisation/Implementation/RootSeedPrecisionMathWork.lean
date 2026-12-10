module

public import SpectralRegularisation.Implementation.RootSeedPrecisionOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionMachine
open DeterministicSpectralRegularisation

theorem self_le_pow_two (n : ℕ) : n ≤ 2^n :=by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 < (2:ℕ)^n:=pow_pos (by decide) n
    rw [pow_succ]
    omega

theorem targetQ_power_bound (n : ℕ) : targetQ n ≤ 2^(8+4*n) :=by
  have hn:=self_le_pow_two n
  have h2:=Nat.mul_le_mul hn hn
  have h4:=Nat.mul_le_mul h2 h2
  calc
    targetQ n ≤ 256*((2^n*2^n)*(2^n*2^n)) :=Nat.mul_le_mul (by decide) h4
    _=2^8*(2^n)^4 :=by norm_num;ring
    _=2^(8+n*4) :=by rw [pow_add,pow_mul]
    _=2^(8+4*n) :=by rw [Nat.mul_comm n 4]

theorem budget_of_covers (n bits : ℕ) (hn : 0 < n) (hq : targetQ n ≤ 2^bits) :
    2*(1/2:ℝ)^bits ≤ NLARootSeedProductBudget.seedEpsilon n :=by
  have hnR : 0 < (n:ℝ):=by exact_mod_cast hn
  have hD : 0 < 100*(n:ℝ)^4:=mul_pos (by norm_num) (pow_pos hnR 4)
  have hP : 0 < (2:ℝ)^bits:=pow_pos (by norm_num) bits
  have hqR : (200:ℝ)*(((n:ℝ)*(n:ℝ))*((n:ℝ)*(n:ℝ))) ≤ (2:ℝ)^bits :=by
    unfold targetQ at hq
    exact_mod_cast hq
  have hScaled : 2*(100*(n:ℝ)^4) ≤ (2:ℝ)^bits :=by
    convert hqR using 1 <;> ring
  change 2*(1/2:ℝ)^bits ≤ 1/(100*(n:ℝ)^4)
  apply (le_div_iff₀ hD).2
  rw [one_div_pow]
  have hFrac : 2*(1/(2:ℝ)^bits)*(100*(n:ℝ)^4)=(2*(100*(n:ℝ)^4))/(2:ℝ)^bits :=by ring
  rw [hFrac]
  exact (div_le_iff₀ hP).2 (by simpa only [one_mul] using hScaled)

theorem Output.bit_bound {s f : MachineState} (h : Output s f) : f.indices 18 ≤ 8+4*s.indices 0 :=
  h.minimal _ (targetQ_power_bound (s.indices 0))

theorem Output.precision_budget {s f : MachineState} (h : Output s f) (hn : 0 < s.indices 0) :
    2*(1/2:ℝ)^(f.indices 18) ≤ NLARootSeedProductBudget.seedEpsilon (s.indices 0) :=
  budget_of_covers _ _ hn h.covers

end NLARootSeedPrecisionMachine
end
