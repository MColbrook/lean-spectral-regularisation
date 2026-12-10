module

public import SpectralRegularisation.Implementation.DenseSkinnySetupWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyGeometry
open NLADenseSkinnySetup NLAThinProductBlocking

theorem fresh_covers (n w a b out : ℕ) :
    a+2*n*n ≤ freshBase n w a b out ∧ b+2*n*w ≤ freshBase n w a b out ∧
      out+2*n*w ≤ freshBase n w a b out := by
  unfold freshBase
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),le_max_right _ _⟩

theorem block_end_le (n w i : ℕ) (hi : i < blockCount n w) : i*w+w ≤ paddedOrder n w := by
  have h := Nat.mul_le_mul_right w (show i+1 ≤ blockCount n w by omega)
  dsimp only [paddedOrder]
  nlinarith only [h]

theorem tile_ordered (n w a b out : ℕ) :
    freshBase n w a b out ≤ tileA n w a b out ∧
      tileA n w a b out+2*w*w = tileB n w a b out ∧
      tileB n w a b out+2*w*w = tileC n w a b out := by
  exact ⟨by unfold tileA;omega,rfl,rfl⟩

theorem scatter_window_before_tiles (n w a b out row : ℕ) (hRow : row < blockCount n w) :
    freshBase n w a b out+2*(row*w*w)+2*w*w ≤ tileA n w a b out := by
  have hR := block_end_le n w row hRow
  have hMul := Nat.mul_le_mul_right w hR
  unfold tileA
  nlinarith only [hMul,Nat.zero_le (paddedOrder n w)]

theorem scatter_row_end_within_output (n w a b out row r : ℕ)
    (hRow : row < blockCount n w) (hr : r < w) :
    freshBase n w a b out+2*(row*w*w)+2*w*r+2*w ≤
      freshBase n w a b out+2*paddedOrder n w*w := by
  have hR := block_end_le n w row hRow
  have hRowWord : row*w+r+1 ≤ paddedOrder n w := by omega
  have hMul := Nat.mul_le_mul_right w hRowWord
  nlinarith only [hMul]

theorem scatter_frame_outside_output (n w a b out row x : ℕ)
    (hRow : row < blockCount n w)
    (hx : x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*w ≤ x) :
    ∀ r < w, x < freshBase n w a b out+2*(row*w*w)+2*w*r ∨
      freshBase n w a b out+2*(row*w*w)+2*w*r+2*w ≤ x := by
  intro r hr
  have h := scatter_row_end_within_output n w a b out row r hRow hr
  omega

end NLADenseSkinnyGeometry
