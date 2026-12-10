module

public import SpectralRegularisation.Implementation.RootTerminalFastAdvanceWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork
public import SpectralRegularisation.Implementation.FFTClientReferencePencilLogWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
  NLARootGeneralGenerator NLAFFTClientReferencePencilLog NLAFFTClientScalarLogBounds
  NLAFFTClientReferenceScalarLog NLAFFTClientBatchedCoreArbitraryLogScale

theorem terminal_log_size (p : Parameters) : logSize (p.n+2)≤10*p.L := by
  have dim:=dimension_log_within_level p
  have pn:=p.order
  have lv:=p.level_positive
  have cap : p.n+1≤2^p.L:=((Nat.clog_le_iff_le_pow (by decide : 1<2)).mp dim)
  have top : p.n+2+2≤2^(p.L+1):=by rw [pow_succ];omega
  have bound:=Nat.clog_le_of_le_pow top
  unfold logSize
  omega

def pencilCoefficient : ℕ := 16*NLAFFTClientReferencePencilLog.pairConstant*10^5+125

theorem terminal_pencil_clock (p : Parameters) : NLARootFirstIndividualPencil.clock p.n≤
    pencilCoefficient*(p.n+1)*p.L^5 := by
  have lv:=p.level_positive
  have L5 : 1≤p.L^5:=Nat.one_le_pow _ _ lv
  have l:=terminal_log_size p
  have wt : degreeWeight p.n ≤ 2*(p.n+1)*(10*p.L)^5:=by
    unfold degreeWeight
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left l 5)
  have raw:=NLAFFTClientReferencePencilLog.pair_clock_bound 32 p.n 0
  let c:=NLAFFTClientReferencePencilLog.pairConstant
  have core : NLAFFTClientReferenceCauchyPencilPairProgram.clock 32 p.n 0≤
      c*8*(2*(p.n+1)*(10*p.L)^5) := by simpa [c] using raw.trans (Nat.mul_le_mul_left _ wt)
  have nupper : p.n+1≤(p.n+1)*p.L^5:=Nat.le_mul_of_pos_right _ L5
  unfold NLARootFirstIndividualPencil.clock pencilCoefficient
  change _≤(16*c*10^5+125)*(p.n+1)*p.L^5
  nlinarith only [core,nupper]

theorem terminal_width_one (p : Parameters) :
    adoptionEnvelope p.n 1+cofactorWeight p.n 1 ≤ 34*10^6*((p.n:ℝ)+1)^2*(p.L:ℝ)^6 := by
  have logCap : (logSize (p.n+2):ℝ)≤10*(p.L:ℝ):=by exact_mod_cast terminal_log_size p
  have lg : logSix p.n≤(10*(p.L:ℝ))^6:=pow_le_pow_left₀ (Nat.cast_nonneg _) logCap 6
  have n:=Nat.cast_nonneg (α:=ℝ) p.n
  have factor : (p.n:ℝ)^2*2+(p.n:ℝ)*32≤34*((p.n:ℝ)+1)^2:=by nlinarith only [n,sq_nonneg (p.n:ℝ)]
  have paid:=mul_le_mul lg factor (by positivity) (by positivity : 0≤(10*(p.L:ℝ))^6)
  unfold adoptionEnvelope cofactorWeight
  norm_num
  nlinarith only [paid]

#print axioms terminal_log_size
#print axioms terminal_pencil_clock
#print axioms terminal_width_one
end NLARootTerminalClock
end
