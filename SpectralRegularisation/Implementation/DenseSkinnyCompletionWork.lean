module

public import SpectralRegularisation.Implementation.DenseSkinnyGridInvariantWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyCompletion
open Matrix NLADenseSkinnySetup NLADenseSkinnyGridInvariant NLADenseSkinnyOutputViews
open NLADenseSkinnyBlockSum NLARectangularTileGeometry NLAThinProductBlocking

theorem completed_grid_values (q R n w a b out : ℕ) (hw : 0 < w)
    (initial s : DeterministicSpectralRegularisation.MachineState)
    (h : GridInvariant q R n w a b out (blockCount n w) 0 initial s) :
    NLADenseSkinnyTileInputs.readSkinny s.memory (freshBase n w a b out) n w =
      NLADenseSkinnyTileInputs.readDense initial.memory a n*
        NLADenseSkinnyTileInputs.readSkinny initial.memory b n w := by
  have hCover : n ≤ blockCount n w*w := NLAThinProductBlocking.blockCount_cover n w hw
  ext i j
  let row := i.val/w
  let r := i.val%w
  have hr : r < w := Nat.mod_lt _ hw
  have hPlace : row*w+r = i.val := by
    simpa [row,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.val w
  have hRow : row < blockCount n w := by
    by_contra hn
    have hMul := Nat.mul_le_mul_right w (show blockCount n w ≤ row by omega)
    nlinarith only [hMul,hCover,hPlace,i.isLt,Nat.zero_le r]
  have hBlocks := congrArg (fun Q : Matrix (Fin w) (Fin w) ℂ => Q ⟨r,hr⟩ j) (h.blocks row hRow)
  simp only [hRow,ite_true] at hBlocks
  have hComplete := cumulative_complete (NLADenseSkinnyTileInputs.readDense initial.memory a n)
    (NLADenseSkinnyTileInputs.readSkinny initial.memory b n w) row (blockCount n w) hCover ⟨r,hr⟩ j
  have hInside : row*w+r < n := by omega
  rw [dif_pos hInside] at hComplete
  rw [hComplete] at hBlocks
  rw [outputBlock_entry] at hBlocks
  simp only [Fin.val_mk] at hBlocks
  have hIndex : (⟨row*w+r,hInside⟩ : Fin n) = i := Fin.ext hPlace
  rw [hIndex,hPlace] at hBlocks
  exact hBlocks

end NLADenseSkinnyCompletion
