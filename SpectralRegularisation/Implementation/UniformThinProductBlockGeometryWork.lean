module

public import SpectralRegularisation.Implementation.UniformThinProductScatterWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductBlockGeometry
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open NLARectangularTileGeometry NLAUniformThinProductSetup NLAUniformThinProductGeometry
open NLAThinProductBlocking
open scoped BigOperators

theorem readBlock_cell (memory : ℕ → ℝ) (base stride width row column : ℕ) (r c : Fin width) :
    readBlock memory base stride width row column r c =
      readCell memory base stride (row*width+r.val) (column*width+c.val) := by
  have hAddress : base+2*(row*width*stride+column*width)+2*(stride*r.val+c.val) =
      base+2*((row*width+r.val)*stride+(column*width+c.val)) := by ring
  simp only [readBlock,NLAMatrixBlockGather.complexWord,readCell,address]
  rw [hAddress]

theorem tileProduct_entry_padded {n w : ℕ} (U : Matrix (Fin n) (Fin w) ℂ)
    (V : Matrix (Fin w) (Fin n) ℂ) (row column : ℕ) (r c : Fin w) :
    tileProduct U V row column r c =
      if hR : row*w+r.val < n then
        if hC : column*w+c.val < n then (U*V) ⟨row*w+r.val,hR⟩ ⟨column*w+c.val,hC⟩ else 0
      else 0 := by
  by_cases hR : row*w+r.val < n <;> by_cases hC : column*w+c.val < n <;>
    simp [tileProduct,Matrix.mul_apply,leftTile,rightTile,hR,hC]

theorem outside_other_tile_row (n w base row column otherRow otherColumn r c t bit : ℕ)
    (hColumn : column < blockCount n w) (hOtherColumn : otherColumn < blockCount n w)
    (hr : r < w) (hc : c < w) (ht : t < w) (hBit : bit < 2)
    (hDifferent : otherRow ≠ row ∨ otherColumn ≠ column) :
    address base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c)+bit <
        base+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*t ∨
      base+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*t+2*w ≤
        address base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c)+bit := by
  let x := address base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c)+bit
  let start := base+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*t
  change x < start ∨ start+2*w ≤ x
  by_contra hNot
  have hIn : start ≤ x ∧ x < start+2*w := by omega
  let offset := x-start
  have hOffset : offset < 2*w := by omega
  let currentColumn := offset/2
  let currentBit := offset%2
  have hCurrentColumn : currentColumn < w := by
    have h := Nat.div_mul_le_self offset 2
    dsimp only [currentColumn]
    nlinarith only [h,hOffset]
  have hCurrentBit : currentBit < 2 := Nat.mod_lt _ (by decide)
  have hRemainder := quotient_remainder_index offset 2
  have hWord : address base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c)+bit =
      address base (paddedOrder n w) (row*w+t) (column*w+currentColumn)+currentBit := by
    calc
      address base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c)+bit = start+offset := by omega
      _ = start+2*currentColumn+currentBit := by dsimp only [currentColumn,currentBit];omega
      _ = address base (paddedOrder n w) (row*w+t) (column*w+currentColumn)+currentBit := by dsimp only [start,address];ring
  have hEnd := block_end_le n w column hColumn
  have hOtherEnd := block_end_le n w otherColumn hOtherColumn
  have hPair := address_word_injective base (paddedOrder n w) (otherRow*w+r) (otherColumn*w+c) bit
    (row*w+t) (column*w+currentColumn) currentBit (by omega) (by omega) hBit hCurrentBit hWord
  have hRows := rectangular_index_injective w otherRow r row t hr ht hPair.1
  have hColumns := rectangular_index_injective w otherColumn c column currentColumn hc hCurrentColumn hPair.2.1
  omega

theorem scatter_preserves_other_block (n w base row column otherRow otherColumn : ℕ)
    (hColumn : column < blockCount n w) (hOtherColumn : otherColumn < blockCount n w)
    (hDifferent : otherRow ≠ row ∨ otherColumn ≠ column) (before after : ℕ → ℝ)
    (hFrame : ∀ x, (∀ t < w,
      x < base+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*t ∨
      base+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*t+2*w ≤ x) → after x = before x) :
    readBlock after base (paddedOrder n w) w otherRow otherColumn =
      readBlock before base (paddedOrder n w) w otherRow otherColumn := by
  ext r c
  simp only [readBlock_cell]
  apply Complex.ext
  · apply hFrame
    intro t ht
    simpa only [Nat.add_zero] using outside_other_tile_row n w base row column otherRow otherColumn r.val c.val t 0
      hColumn hOtherColumn r.isLt c.isLt ht (by decide) hDifferent
  · apply hFrame
    intro t ht
    exact outside_other_tile_row n w base row column otherRow otherColumn r.val c.val t 1
      hColumn hOtherColumn r.isLt c.isLt ht (by decide) hDifferent

/-- All computed tiles determine the complete padded product. This is the
semantic bridge used after the actual grid loop, not a supplied grid witness. -/
theorem all_tiles_determine_product (n w base : ℕ) (hw : 0 < w) (memory : ℕ → ℝ)
    (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ)
    (hTiles : ∀ row < blockCount n w, ∀ column < blockCount n w,
      readBlock memory base (paddedOrder n w) w row column = tileProduct U V row column) :
    ∀ i j : Fin (paddedOrder n w), readMatrix memory base (paddedOrder n w) i j =
      if hI : i.val < n then if hJ : j.val < n then (U*V) ⟨i.val,hI⟩ ⟨j.val,hJ⟩ else 0 else 0 := by
  intro i j
  have hRow : i.val/w < blockCount n w := by
    have h := Nat.div_mul_le_self i.val w
    exact Nat.lt_of_mul_lt_mul_right (h.trans_lt i.isLt)
  have hColumn : j.val/w < blockCount n w := by
    have h := Nat.div_mul_le_self j.val w
    exact Nat.lt_of_mul_lt_mul_right (h.trans_lt j.isLt)
  let r : Fin w := ⟨i.val%w,Nat.mod_lt i.val hw⟩
  let c : Fin w := ⟨j.val%w,Nat.mod_lt j.val hw⟩
  have h := congrFun (congrFun (hTiles (i.val/w) hRow (j.val/w) hColumn) r) c
  rw [readBlock_cell,tileProduct_entry_padded] at h
  simpa only [NLAThinTileInputs.readMatrix_cell,r,c,quotient_remainder_index] using h

end NLAUniformThinProductBlockGeometry
