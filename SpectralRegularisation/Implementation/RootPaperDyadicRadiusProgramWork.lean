module

public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section

/-! Fixed ordinary radius code and its raw scalar threshold. Only the
halving loop's ordinary comparison/multiplication/counter instructions
can repeat; every instruction is accounted for in the endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

def threshold (initial : MachineState) : ℝ :=
  (initial.registers 90000)^2*(initial.indices 107700:ℝ)/
    ((2:ℝ)^40*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ))

def denominator (initial : MachineState) : ℝ :=
  (2:ℝ)^40*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ)

def radiusProgram : Program := [
  .indexToReal 106181 0 1,.indexToReal 106182 107700 2,
  .indexToReal 106183 91010 3,.literal 106184 1099511627776 4,
  .mul 106185 90000 90000 5,.mul 106186 106181 106181 6,
  .mul 106187 106184 106186 7,.mul 106187 106187 106183 8,
  .mul 106188 106185 106182 9,.div 106189 106188 106187 10,
  .literal 106181 (1/2) 11,.literal 106180 1 12,
  .indexLiteral 107701 0 13,.indexLiteral 107702 1 14,
  .mul 106182 106180 106180 15,.branchLT 106189 106182 16 18,
  .mul 106180 106180 106181 17,.indexAdd 107701 107701 107702 14,.halt]

theorem program_length : radiusProgram.length=19 := by rfl

theorem denominator_positive (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) : 0 < denominator initial := by
  have hN : (0:ℝ) < initial.indices 0:=by exact_mod_cast (show 0 < initial.indices 0 by omega)
  have hLr : (0:ℝ) < initial.indices 91010:=by exact_mod_cast (show 0 < initial.indices 91010 by omega)
  exact mul_pos (mul_pos (by norm_num) (pow_pos hN 2)) hLr

theorem threshold_positive (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) (hm : 1 ≤ initial.indices 107700)
    (hd : 0 < initial.registers 90000) : 0 < threshold initial := by
  have hM : (0:ℝ) < initial.indices 107700:=by exact_mod_cast (show 0 < initial.indices 107700 by omega)
  exact div_pos (mul_pos (pow_pos hd 2) hM) (denominator_positive initial hn hL)

theorem denominator_ge_dimension (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) : (initial.indices 0:ℝ) ≤ denominator initial := by
  have hN : (1:ℝ) ≤ initial.indices 0:=by exact_mod_cast hn
  have hLr : (1:ℝ) ≤ initial.indices 91010:=by exact_mod_cast hL
  have hN2 : (initial.indices 0:ℝ) ≤ (initial.indices 0:ℝ)^2:=by nlinarith only [hN]
  have hN0 : (0:ℝ) ≤ (initial.indices 0:ℝ)^2:=sq_nonneg _
  have hNL : (initial.indices 0:ℝ)^2 ≤ (initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLr hN0
  have hNL0 : (0:ℝ) ≤ (initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ):=by positivity
  have hC : (1:ℝ) ≤ (2:ℝ)^40:=by norm_num
  have hLast:=mul_le_mul_of_nonneg_right hC hNL0
  exact (hN2.trans hNL).trans (by simpa only [one_mul,denominator,mul_assoc] using hLast)

theorem threshold_lt_one (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) (hm : 1 ≤ initial.indices 107700)
    (hmn : initial.indices 107700 ≤ initial.indices 0)
    (hd : 0 < initial.registers 90000) (hu : initial.registers 90000 < 1/2) :
    threshold initial < 1 := by
  have hD:=denominator_positive initial (by omega) hL
  have hDN:=denominator_ge_dimension initial (by omega) hL
  have hM : (0:ℝ) < initial.indices 107700:=by exact_mod_cast (show 0 < initial.indices 107700 by omega)
  have hMN : (initial.indices 107700:ℝ) ≤ (initial.indices 0:ℝ):=by exact_mod_cast hmn
  have hDelta : (initial.registers 90000)^2 < 1:=by nlinarith only [hd,hu]
  have hNum : (initial.registers 90000)^2*(initial.indices 107700:ℝ) < (initial.indices 107700:ℝ) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hDelta hM
  exact (div_lt_one hD).2 (hNum.trans_le (hMN.trans hDN))

end NLARootPaperDyadicRadius
end
