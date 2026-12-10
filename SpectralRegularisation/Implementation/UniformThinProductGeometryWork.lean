module

public import SpectralRegularisation.Implementation.UniformThinProductSetupWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductGeometry
open NLAUniformThinProductSetup NLAThinProductBlocking

theorem fresh_covers (n w a b out : ℕ) :
    a+2*n*w ≤ freshBase n w a b out ∧ b+2*w*n ≤ freshBase n w a b out ∧
      out+2*n*n ≤ freshBase n w a b out := by
  unfold freshBase
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),le_max_right _ _⟩

theorem block_end_le (n w i : ℕ) (hi : i < blockCount n w) : i*w+w ≤ paddedOrder n w := by
  have h := Nat.mul_le_mul_right w (show i+1 ≤ blockCount n w by omega)
  dsimp only [paddedOrder]
  nlinarith only [h]

theorem tile_ordered (n w a b out : ℕ) :
    freshBase n w a b out ≤ tileA n w a b out ∧
      tileA n w a b out+2*w*w = tileB n w a b out ∧
      tileB n w a b out+2*w*w = tileC n w a b out := by
  exact ⟨by unfold tileA;omega,rfl,rfl⟩

/-- The allocated gap pays for the older strided kernel's conservative span,
including the extra last-column offset; no disjointness is guessed. -/
theorem scatter_window_before_tiles (n w a b out row column : ℕ)
    (hRow : row < blockCount n w) (hColumn : column < blockCount n w) :
    freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*w ≤ tileA n w a b out := by
  have hR := block_end_le n w row hRow
  have hC := block_end_le n w column hColumn
  have hMul := Nat.mul_le_mul_right (paddedOrder n w) hR
  unfold tileA
  nlinarith only [hMul,hC,Nat.zero_le w]

theorem scatter_row_end_within_output (n w a b out row column r : ℕ)
    (hRow : row < blockCount n w) (hColumn : column < blockCount n w) (hr : r < w) :
    freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*r+2*w ≤
      freshBase n w a b out+2*paddedOrder n w*paddedOrder n w := by
  have hR := block_end_le n w row hRow
  have hC := block_end_le n w column hColumn
  have hRowWord : row*w+r+1 ≤ paddedOrder n w := by omega
  have hMul := Nat.mul_le_mul_right (paddedOrder n w) hRowWord
  nlinarith only [hMul,hC]

theorem scatter_frame_outside_output (n w a b out row column x : ℕ)
    (hRow : row < blockCount n w) (hColumn : column < blockCount n w)
    (hx : x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ x) :
    ∀ r < w, x < freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*r ∨
      freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*r+2*w ≤ x := by
  intro r hr
  have h := scatter_row_end_within_output n w a b out row column r hRow hColumn hr
  omega

end NLAUniformThinProductGeometry
