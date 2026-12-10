module

/- Attributed source port of PolynomialProductTileStateWork; original pinned source SHA256 51f1846f485cadece3f867cebe41ee82e2edcbe3b88ce711d07ad95529f808bf. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileState
open NLAFFTClientPolynomialProductTileData

theorem crop_available (L : Layout) (row : ℕ) (hr : row < L.order)
    (hKeep : L.keep ≤ samples L) :
    NLABatchedPolynomialWindowData.available (cropLayout L) row=L.keep := by
  have hPos : 1 ≤ L.order := by omega
  have hWidth:=Nat.mul_le_mul_right (samples L) hPos
  have hRows:=Nat.mul_le_mul_right (L.order*samples L) (show row+1 ≤ L.order by omega)
  simp only [NLABatchedPolynomialWindowData.available,cropLayout,Nat.zero_add]
  apply Nat.min_eq_left
  have hSum : row*(L.order*samples L)+L.keep ≤ cells L*samples L := by
    dsimp only [cells]
    nlinarith only [hKeep,hWidth,hRows]
  omega

theorem cropped_word (L : Layout) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (cropLayout L) memory initial (cells L))
    (row col k bit : ℕ) (hr : row < L.order) (hc : col < L.order)
    (hk : k < L.keep) (hbit : bit < 2) (hKeep : L.keep ≤ samples L) :
    memory (cropBase L+2*((row*L.order+col)*L.keep+k)+bit)=
      initial (coefficientBase L+2*((row*L.order+col)*samples L+k)+bit) := by
  have hPos : 0 < L.order := by omega
  have hRows:=Nat.mul_le_mul_right L.order (show row+1 ≤ L.order by omega)
  have hEntry : row*L.order+col < cells L := by dsimp only [cells];nlinarith only [hRows,hc]
  have hDiv : (row*L.order+col)/L.order=row := by
    rw [show row*L.order+col=L.order*row+col by ring,Nat.mul_add_div hPos,
      Nat.div_eq_of_lt hc,Nat.add_zero]
  have hMod : (row*L.order+col)%L.order=col := by
    rw [show row*L.order+col=L.order*row+col by ring,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  have hAvail:=crop_available L row hr hKeep
  have hOff : 2*k+bit < 2*L.keep := by omega
  have hTest : (cropLayout L).rowStart+row < (cropLayout L).sourceRows ∧
      (cropLayout L).colStart+col < (cropLayout L).sourceCols ∧
      2*(cropLayout L).shift ≤ 2*k+bit ∧
      2*k+bit < 2*(cropLayout L).shift+2*NLABatchedPolynomialWindowData.available (cropLayout L) row := by
    rw [hAvail]
    simpa only [cropLayout,Nat.zero_add,Nat.mul_zero] using
      (show row < L.order ∧ col < L.order ∧ 0 ≤ 2*k+bit ∧ 2*k+bit < 2*L.keep from
        ⟨hr,hc,Nat.zero_le _,hOff⟩)
  have hMem:=hCompleted (row*L.order+col) hEntry (2*k+bit) hOff
  change memory (cropBase L+(row*L.order+col)*(2*L.keep)+(2*k+bit))=
    NLABatchedPolynomialWindowData.expectedWord (cropLayout L) initial
      ((row*L.order+col)/L.order) ((row*L.order+col)%L.order) (2*k+bit) at hMem
  rw [hDiv,hMod] at hMem
  unfold NLABatchedPolynomialWindowData.expectedWord at hMem
  rw [if_pos hTest] at hMem
  simp only [cropLayout,NLABatchedPolynomialWindowData.sourceCursor,
    NLABatchedPolynomialWindowData.rowBase,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,
    Nat.zero_add,Nat.sub_zero] at hMem
  convert hMem using 1 <;> congr 1 <;> ring

theorem cropped_coefficient (L : Layout) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (cropLayout L) memory initial (cells L))
    (row col k : ℕ) (hr : row < L.order) (hc : col < L.order)
    (hk : k < L.keep) (hKeep : L.keep ≤ samples L) :
    NLAPolynomialTileAccumulateState.coefficient memory (cropBase L) L.order L.keep row col k=
      NLAPolynomialDegree.readComplex initial (coefficientBase L) ((row*L.order+col)*samples L+k) := by
  apply Complex.ext
  · exact cropped_word L initial memory hCompleted row col k 0 hr hc hk (by decide) hKeep
  · exact cropped_word L initial memory hCompleted row col k 1 hr hc hk (by decide) hKeep

end NLAFFTClientPolynomialProductTileState
