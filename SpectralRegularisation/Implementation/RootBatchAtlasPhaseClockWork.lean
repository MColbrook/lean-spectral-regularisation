module

public import SpectralRegularisation.Implementation.RootBatchAtlasClockEnvelopeWork
public import SpectralRegularisation.Implementation.RootBatchMomentExponentBalanceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTauInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootPhaseParameters

def atlasPhaseConstant (c : ℕ) : ℕ := 50000000*8388608*(20000+c)*9437184

/-- Specialize the physical atlas tariff at its actual integer Taylor
depth, precision and phase rank. The only remaining workspace obligation
is the explicitly bounded logarithm of the three actual address spans. -/
theorem complete_atlas_phase_clock (n k r τ B H L c : ℕ) (n1 : 1≤n) (kn : k≤n)
    (rank : r≤phaseK n+1) (logN : Nat.clog 2 (2*n)≤L)
    (header : H≤c*(L+1)) (tauUpper : (τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ))
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H)
    (ls : Nat.clog 2 (productSlabEnd
      (B+featureSlabSize (τ+14) k (r*taylorDepth τ n)) k (r*taylorDepth τ n) ((τ+14)+1)+1)≤H) :
    (completeAtlasClock (τ+14) n k r (taylorDepth τ n) B (momentPrecision τ n):ℝ)≤
      (atlasPhaseConstant c:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^3 := by
  let s:=taylorDepth τ n
  let p:=momentPrecision τ n
  have s1:1≤s:=by dsimp [s,taylorDepth];omega
  have degree:s+1≤512*(τ+14)*(L+1):=by
    dsimp only [s,taylorDepth]
    calc
      _ ≤ 128*(τ+L+20)+1:=by gcongr
      _ ≤ _:=by ring_nf;omega
  have feature:r*s+1≤1024*(phaseK n+1)*(τ+14)*(L+1):=by
    calc
      _ ≤ (r+1)*(s+1):=by nlinarith only [Nat.zero_le r,Nat.zero_le s]
      _ ≤ (2*(phaseK n+1))*(512*(τ+14)*(L+1)):=Nat.mul_le_mul (by omega) degree
      _ = _:=by ring
  have packing:momentPackingBits n p+H+1≤(20000+c)*(τ+14)*(L+1):=by
    dsimp only [p,momentPackingBits,momentPrecision]
    calc
      _ ≤ 4096*(τ+L+64)+20*L+64+c*(L+1)+1:=by gcongr
      _ ≤ _:=by ring_nf;omega
  have envelope:=complete_atlas_clock_envelope (τ+14) n k r s B p H kn s1 lk lb ls
  have power:n+1≤2*n:=by omega
  have levels:(τ+14)+1≤2*(τ+14):=by omega
  have scale:(n+1)*((τ+14)+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1)≤
      8388608*(20000+c)*n*(phaseK n+1)^2*(τ+14)^5*(L+1)^3:=by
    calc
      _ ≤ (2*n)*(2*(τ+14))^2*(1024*(phaseK n+1)*(τ+14)*(L+1))^2*
          ((20000+c)*(τ+14)*(L+1)):=by gcongr
      _ = _:=by ring
  let C0:ℕ:=50000000*8388608*(20000+c)
  have raw:completeAtlasClock (τ+14) n k r s B p≤
      C0*(n*(phaseK n+1)^2*(τ+14)^5)*(L+1)^3:=by
    calc
      _ ≤ 50000000*((n+1)*((τ+14)+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1)):=by
        simpa only [mul_assoc] using envelope
      _ ≤ 50000000*(8388608*(20000+c)*n*(phaseK n+1)^2*(τ+14)^5*(L+1)^3):=
        Nat.mul_le_mul_left 50000000 scale
      _ = _:=by dsimp only [C0];ring
  have realRaw:(completeAtlasClock (τ+14) n k r s B p:ℝ)≤
      (C0:ℝ)*((n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5)*((L:ℝ)+1)^3:=by
    exact_mod_cast raw
  have balanced:=moment_phase_power_balance n τ n1 tauUpper
  change (completeAtlasClock (τ+14) n k r s B p:ℝ)≤_
  calc
    _ ≤ (C0:ℝ)*((n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5)*((L:ℝ)+1)^3:=realRaw
    _ ≤ (C0:ℝ)*(9437184*(n:ℝ)^(1+545/576:ℝ))*((L:ℝ)+1)^3:=by gcongr
    _ = _:=by dsimp only [atlasPhaseConstant,C0];push_cast;ring
#print axioms complete_atlas_phase_clock
end NLARootBatch.MomentGeometry
end
