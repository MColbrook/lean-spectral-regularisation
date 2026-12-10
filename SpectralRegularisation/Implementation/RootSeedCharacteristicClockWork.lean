module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation

theorem extra_clock_bound (n : ℕ) :
    NLAOrdinaryRectangularProductProgram.clock 1 n+13*n+59 ≤ 100*(n+1)^3 :=by
  unfold NLAOrdinaryRectangularProductProgram.clock
  ring_nf
  omega

theorem characteristic_clock_bound (n tb : ℕ) (C : ℝ)
    (hb : (tb:ℝ) ≤ (C+900)*((n+1:ℕ):ℝ)^(3:ℕ)) :
    ((18+1+tb+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 n+1+
      3+1+(13*n+13)+1+13+1:ℕ):ℝ) ≤ (C+1000)*((n+1:ℕ):ℝ)^(3:ℕ) :=by
  have hExtra : ((NLAOrdinaryRectangularProductProgram.clock 1 n+13*n+59:ℕ):ℝ) ≤
      100*((n+1:ℕ):ℝ)^(3:ℕ) :=by exact_mod_cast extra_clock_bound n
  have hTime : 18+1+tb+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 n+1+
      3+1+(13*n+13)+1+13+1=tb+(NLAOrdinaryRectangularProductProgram.clock 1 n+13*n+59) :=by omega
  rw [hTime,Nat.cast_add]
  calc
    _ ≤ (C+900)*((n+1:ℕ):ℝ)^(3:ℕ)+100*((n+1:ℕ):ℝ)^(3:ℕ) :=add_le_add hb hExtra
    _=(C+1000)*((n+1:ℕ):ℝ)^(3:ℕ) :=by ring

end NLARootSeedCharacteristicMachine
end
