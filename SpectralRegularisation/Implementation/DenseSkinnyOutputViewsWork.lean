module

public import SpectralRegularisation.Implementation.DenseSkinnyScatterWork
public import SpectralRegularisation.Implementation.DenseSkinnyBlockSumWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyOutputViews
open Matrix NLAMatrixMemoryRefinement NLARectangularTileGeometry
open NLADenseSkinnySetup NLADenseSkinnyGeometry

def outputBlock (memory : ℕ → ℝ) (base w row : ℕ) : Matrix (Fin w) (Fin w) ℂ :=
  readBlock memory base w w row 0

theorem outputBlock_entry (memory : ℕ → ℝ) (base w row : ℕ) (r c : Fin w) :
    outputBlock memory base w row r c = readCell memory base w (row*w+r.val) c.val := by
  apply Complex.ext <;>
    simp only [outputBlock,readBlock,readCell,address,NLAMatrixBlockGather.complexWord]
  all_goals congr 1 <;> ring

theorem outputBlock_low_frame (before after : ℕ → ℝ) (n w base stop row : ℕ)
    (hRow : row < NLAThinProductBlocking.blockCount n w)
    (hEnd : base+2*paddedOrder n w*w ≤ stop) (hm : ∀ x, x < stop → after x = before x) :
    outputBlock after base w row = outputBlock before base w row := by
  ext r c
  have hRowBound : row*w+r.val < paddedOrder n w := by
    have hb := block_end_le n w row hRow
    omega
  have h0 := address_word_bounds base (paddedOrder n w) w (row*w+r.val) c.val 0
    hRowBound c.isLt (by decide)
  have h1 := address_word_bounds base (paddedOrder n w) w (row*w+r.val) c.val 1
    hRowBound c.isLt (by decide)
  rw [outputBlock_entry,outputBlock_entry]
  apply Complex.ext
  · exact hm _ (by simpa using h0.2.trans_le hEnd)
  · exact hm _ (h1.2.trans_le hEnd)

theorem outputBlock_zero (memory : ℕ → ℝ) (n w base row : ℕ)
    (hRow : row < NLAThinProductBlocking.blockCount n w)
    (hZero : NLADenseSkinnyTileInputs.readSkinny memory base (paddedOrder n w) w = 0) :
    outputBlock memory base w row = 0 := by
  ext r c
  have hRowBound : row*w+r.val < paddedOrder n w := by
    have hb := block_end_le n w row hRow
    omega
  have hv := congrArg (fun Q : Matrix (Fin (paddedOrder n w)) (Fin w) ℂ => Q ⟨row*w+r.val,hRowBound⟩ c) hZero
  rw [outputBlock_entry]
  exact hv

theorem outside_other_row_window (base w target row i j bit r : ℕ)
    (hi : i < w) (hj : j < w) (hb : bit < 2) (hr : r < w) (hDifferent : target ≠ row) :
    address base w (target*w+i) j+bit < base+2*(row*w*w)+2*w*r ∨
      base+2*(row*w*w)+2*w*r+2*w ≤ address base w (target*w+i) j+bit := by
  rcases lt_or_gt_of_ne hDifferent with hLT | hGT
  · left
    have hm0 := Nat.mul_le_mul_right w (show target+1 ≤ row by omega)
    have hiRow : target*w+i+1 ≤ row*w := by nlinarith only [hm0,hi]
    have hm := Nat.mul_le_mul_right w hiRow
    dsimp only [address]
    nlinarith only [hm,hj,hb,Nat.zero_le (w*r)]
  · right
    have hm0 := Nat.mul_le_mul_right w (show row+1 ≤ target by omega)
    have hiRow : row*w+r+1 ≤ target*w := by nlinarith only [hm0,hr]
    have hm := Nat.mul_le_mul_right w hiRow
    dsimp only [address]
    nlinarith only [hm,Nat.zero_le (i*w),Nat.zero_le j,Nat.zero_le bit]

theorem scatter_preserves_other_block (before after : ℕ → ℝ) (base w row target : ℕ)
    (hDifferent : target ≠ row)
    (hm : ∀ x, (∀ r < w, x < base+2*(row*w*w)+2*w*r ∨
      base+2*(row*w*w)+2*w*r+2*w ≤ x) → after x = before x) :
    outputBlock after base w target = outputBlock before base w target := by
  ext r c
  rw [outputBlock_entry,outputBlock_entry]
  apply Complex.ext
  · exact hm _ (fun i hi => outside_other_row_window base w target row r.val c.val 0 i
      r.isLt c.isLt (by decide) hi hDifferent)
  · exact hm _ (fun i hi => outside_other_row_window base w target row r.val c.val 1 i
      r.isLt c.isLt (by decide) hi hDifferent)

end NLADenseSkinnyOutputViews
