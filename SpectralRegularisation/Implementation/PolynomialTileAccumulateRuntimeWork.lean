module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateCallerWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateRuntime
open NLAPolynomialTileAccumulateData

def tileClock (L : Layout) : ℕ :=
  L.order*L.order*(42*L.count+41)+copiedRows L*(12*rowStride L+16)+135

theorem tileClock_bound (L : Layout) (hCols : L.cols ≤ L.order) :
    tileClock L ≤ 200*(L.order*L.order*(L.count+1)+L.order+1) := by
  have hRows:copiedRows L ≤ L.order := (copiedRows_bounds L).1
  have hWidth:=writeback_width L hCols
  have hMass:=Nat.mul_le_mul hRows hWidth
  dsimp only [tileClock]
  nlinarith only [hRows,hMass]

end NLAPolynomialTileAccumulateRuntime
