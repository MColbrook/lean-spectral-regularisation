module

public import SpectralRegularisation.Implementation.QuotientProductWrapperPositiveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperRuntime
open DeterministicSpectralRegularisation
open NLAQuotientProductDFSClock

def scratchWords (P : ℕ) : ℕ := 2048*P
def clockConstant : ℕ := 12*localConstant+564
def clock (P : ℕ) : ℕ := clockConstant*max 1 P*(Nat.clog 2 P+1)^3

theorem positive_clock_bound (P : ℕ) (hpos : 0<P)
    (hupper : NLAFixedArityToom.paddedCount 2 P<2*P) :
    (6*localConstant+32)*NLAFixedArityToom.paddedCount 2 P*(Nat.clog 2 P+1)^3+
      3*Nat.clog 2 P+38*NLAFixedArityToom.paddedCount 2 P+22*P+124 ≤ clock P := by
 let h:=Nat.clog 2 P
 let N:=NLAFixedArityToom.paddedCount 2 P
 let D:=6*localConstant+32
 let c:=(h+1)^3
 have hh : h≤N := NLAToomRadixCapacity.level_le_size 2 h (by decide)
 have hc : 1≤c := by
  have hh : 0<c := by dsimp only [c];positivity
  omega
 have hN : N≤2*P := by omega
 have hmain : D*N*c≤2*D*P*c := by
  have hh:=Nat.mul_le_mul_left D hN
  have hhh:=Nat.mul_le_mul_right c hh
  convert hhh using 1 <;> ring
 have htail : 3*h+38*N+22*P+124≤500*P := by omega
 have htailc : 500*P≤500*P*c := by
  calc
   500*P=500*P*1 := by omega
   _≤500*P*c := Nat.mul_le_mul_left _ hc
 have hsum:=Nat.add_le_add hmain (htail.trans htailc)
 have heq : 2*D*P*c+500*P*c=clock P := by
  rw [clock,max_eq_right (by omega : 1≤P)]
  dsimp only [D,c,h,clockConstant]
  ring
 rw [heq] at hsum
 change D*N*c+3*h+38*N+22*P+124≤clock P
 omega

theorem zero_clock_bound : 23≤clock 0 := by
 have hz : Nat.clog 2 0=0 := by decide
 rw [clock,hz]
 change 23≤clockConstant
 unfold clockConstant
 omega

theorem scratch_linear (P : ℕ) : scratchWords P=2048*P := rfl

end NLAQuotientProductWrapperRuntime
