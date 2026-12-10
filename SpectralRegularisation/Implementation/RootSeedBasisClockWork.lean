module

public import SpectralRegularisation.Implementation.RootSeedBasisChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation

theorem basis_overhead_bound (n ti tc : ℕ) (hi : ti ≤ 700*(n+1)^3) (hc : tc ≤ 100*(n+1)^3) :
    ti+tc+NLAOrdinaryRectangularProductProgram.clock 1 n+47 ≤ 900*(n+1)^3 :=by
  calc
    _ ≤ 700*(n+1)^3+100*(n+1)^3+NLAOrdinaryRectangularProductProgram.clock 1 n+47 :=by omega
    _ ≤ 900*(n+1)^3 :=by
      unfold NLAOrdinaryRectangularProductProgram.clock
      ring_nf
      omega

theorem basis_clock_bound (n ti tc tinv : ℕ) (C : ℝ) (hC : 0 < C)
    (hi : ti ≤ 700*(n+1)^3) (hc : tc ≤ 100*(n+1)^3)
    (hinv : (tinv:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^(3:ℕ)) :
    ((12+1+ti+1+7+1+tc+1+5+1+
      NLAOrdinaryRectangularProductProgram.clock 1 n+1+3+1+tinv+1+11+1:ℕ):ℝ) ≤
      (C+900)*((n+1:ℕ):ℝ)^(3:ℕ) :=by
  have hNat:=basis_overhead_bound n ti tc hi hc
  have hNatR : ((ti+tc+NLAOrdinaryRectangularProductProgram.clock 1 n+47:ℕ):ℝ) ≤
      900*((n+1:ℕ):ℝ)^(3:ℕ) :=by exact_mod_cast hNat
  have hMax : ((max 1 n:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) :=by
    exact_mod_cast (show max 1 n ≤ n+1 by omega)
  have hPower : ((max 1 n:ℕ):ℝ)^(3:ℕ) ≤ ((n+1:ℕ):ℝ)^(3:ℕ) :=by gcongr
  have hInv : (tinv:ℝ) ≤ C*((n+1:ℕ):ℝ)^(3:ℕ) :=
    hinv.trans (mul_le_mul_of_nonneg_left hPower hC.le)
  have hSum : 12+1+ti+1+7+1+tc+1+5+1+
      NLAOrdinaryRectangularProductProgram.clock 1 n+1+3+1+tinv+1+11+1=
      (ti+tc+NLAOrdinaryRectangularProductProgram.clock 1 n+47)+tinv :=by omega
  rw [hSum,Nat.cast_add]
  calc
    _ ≤ 900*((n+1:ℕ):ℝ)^(3:ℕ)+C*((n+1:ℕ):ℝ)^(3:ℕ) :=add_le_add hNatR hInv
    _=(C+900)*((n+1:ℕ):ℝ)^(3:ℕ) :=by ring

end NLARootSeedBasisMachine
end
