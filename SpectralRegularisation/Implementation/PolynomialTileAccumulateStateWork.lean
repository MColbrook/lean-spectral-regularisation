module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateState
open NLAPolynomialTileAccumulateData

def coefficient (memory : ℕ → ℝ) (base cols count row col k : ℕ) : ℂ :=
  ⟨memory (base+2*((row*cols+col)*count+k)),
    memory (base+2*((row*cols+col)*count+k)+1)⟩

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ row < copiedRows L, ∀ col < L.cols, ∀ k < L.count,
    coefficient memory L.output L.cols L.count (L.rowStart+row) col k=
      coefficient initial L.output L.cols L.count (L.rowStart+row) col k+
      coefficient initial L.tile L.order L.count row col k

theorem retained_bounds (L : Layout) (row col : ℕ)
    (hr : row < copiedRows L) (hc : col < L.cols) (hw : L.cols ≤ L.order) :
    L.rowStart+row < L.rows ∧ col < L.order ∧ 0 < L.order ∧
      row*L.order+col < L.order*L.order := by
  have hb:=copiedRows_bounds L
  have hRow : row < L.order := by omega
  have hCol : col < L.order := by omega
  have hm:=Nat.mul_le_mul_right L.order (show row+1 ≤ L.order by omega)
  exact ⟨by omega,hCol,by omega,by nlinarith⟩

theorem window_available (L : Layout) (row col : ℕ)
    (hr : row < copiedRows L) (hc : col < L.cols) :
    NLABatchedPolynomialWindowData.available (windowLayout L) row=L.count := by
  have hb:=copiedRows_bounds L
  have hRows : L.rowStart+row+1 ≤ L.rows := by omega
  have hm:=Nat.mul_le_mul_right (rowStride L) hRows
  have hWidth : L.count ≤ rowStride L := by
    have h:=Nat.mul_le_mul_right L.count (show 1 ≤ L.cols by omega)
    simpa only [Nat.one_mul,rowStride] using h
  change min L.count (L.rows*rowStride L-(L.rowStart+row)*rowStride L)=L.count
  apply Nat.min_eq_left
  have hSum : (L.rowStart+row)*rowStride L+L.count ≤ L.rows*rowStride L := by nlinarith
  omega

theorem gathered_word (L : Layout) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (windowLayout L)
      memory initial (L.order*L.order))
    (row col k bit : ℕ) (hr : row < copiedRows L) (hc : col < L.cols)
    (hk : k < L.count) (hbit : bit < 2) (hw : L.cols ≤ L.order) :
    memory (L.temporary+2*((row*L.order+col)*L.count+k)+bit)=
      initial (L.output+2*(((L.rowStart+row)*L.cols+col)*L.count+k)+bit) := by
  obtain ⟨hRow,hCol,hOrder,hEntry⟩:=retained_bounds L row col hr hc hw
  have hDiv : (row*L.order+col)/L.order=row := by
    rw [show row*L.order+col=L.order*row+col by ring,Nat.mul_add_div hOrder,
      Nat.div_eq_of_lt hCol,Nat.add_zero]
  have hMod : (row*L.order+col)%L.order=col := by
    rw [show row*L.order+col=L.order*row+col by ring,Nat.mul_add_mod,Nat.mod_eq_of_lt hCol]
  have hAvail:=window_available L row col hr hc
  have hOff : 2*k+bit < 2*L.count := by omega
  have hTest : (windowLayout L).rowStart+row < (windowLayout L).sourceRows ∧
      (windowLayout L).colStart+col < (windowLayout L).sourceCols ∧
      2*(windowLayout L).shift ≤ 2*k+bit ∧
      2*k+bit < 2*(windowLayout L).shift+
        2*NLABatchedPolynomialWindowData.available (windowLayout L) row := by
    rw [hAvail]
    simpa only [windowLayout,Nat.zero_add,Nat.mul_zero] using
      (show L.rowStart+row < L.rows ∧ col < L.cols ∧ 0 ≤ 2*k+bit ∧
        2*k+bit < 2*L.count from ⟨hRow,hc,Nat.zero_le _,hOff⟩)
  have hMem:=hCompleted (row*L.order+col) hEntry (2*k+bit) hOff
  change memory (L.temporary+(row*L.order+col)*(2*L.count)+(2*k+bit))=
    NLABatchedPolynomialWindowData.expectedWord (windowLayout L) initial
      ((row*L.order+col)/L.order) ((row*L.order+col)%L.order) (2*k+bit) at hMem
  rw [hDiv,hMod] at hMem
  unfold NLABatchedPolynomialWindowData.expectedWord at hMem
  rw [if_pos hTest] at hMem
  simp only [windowLayout,NLABatchedPolynomialWindowData.sourceCursor,
    NLABatchedPolynomialWindowData.rowBase,rowStride,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
    Nat.sub_zero] at hMem
  convert hMem using 1 <;> congr 1 <;> ring

theorem gathered_coefficient (L : Layout) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (windowLayout L)
      memory initial (L.order*L.order))
    (row col k : ℕ) (hr : row < copiedRows L) (hc : col < L.cols)
    (hk : k < L.count) (hw : L.cols ≤ L.order) :
    coefficient memory L.temporary L.order L.count row col k=
      coefficient initial L.output L.cols L.count (L.rowStart+row) col k := by
  apply Complex.ext
  · exact gathered_word L initial memory hCompleted row col k 0 hr hc hk (by decide) hw
  · exact gathered_word L initial memory hCompleted row col k 1 hr hc hk (by decide) hw

theorem writeback_word (L : Layout) (initial memory : ℕ → ℝ)
    (hCopied : NLAStridedRowCopyData.Copied initial memory (L.order*L.count) (rowStride L)
      L.temporary (destinationStart L) (copiedRows L) (rowStride L))
    (row col k bit : ℕ) (hr : row < copiedRows L) (hc : col < L.cols)
    (hk : k < L.count) (hbit : bit < 2) :
    memory (L.output+2*(((L.rowStart+row)*L.cols+col)*L.count+k)+bit)=
      initial (L.temporary+2*((row*L.order+col)*L.count+k)+bit) := by
  have hm:=Nat.mul_le_mul_right L.count (show col+1 ≤ L.cols by omega)
  have hz : 2*(col*L.count+k)+bit < 2*rowStride L := by
    dsimp only [rowStride]
    nlinarith
  have hMem:=hCopied row hr (2*(col*L.count+k)+bit) hz
  dsimp only [destinationStart,rowStride] at hMem
  convert hMem using 1 <;> congr 1 <;> ring

theorem writeback_coefficient (L : Layout) (initial memory : ℕ → ℝ)
    (hCopied : NLAStridedRowCopyData.Copied initial memory (L.order*L.count) (rowStride L)
      L.temporary (destinationStart L) (copiedRows L) (rowStride L))
    (row col k : ℕ) (hr : row < copiedRows L) (hc : col < L.cols) (hk : k < L.count) :
    coefficient memory L.output L.cols L.count (L.rowStart+row) col k=
      coefficient initial L.temporary L.order L.count row col k := by
  apply Complex.ext
  · exact writeback_word L initial memory hCopied row col k 0 hr hc hk (by decide)
  · exact writeback_word L initial memory hCopied row col k 1 hr hc hk (by decide)

theorem writeback_frame_from_global (L : Layout) (z : ℕ)
    (hz : z < L.output ∨ L.output+2*(L.rows*rowStride L) ≤ z) :
    z < destinationStart L ∨ destinationStart L+copiedRows L*(2*rowStride L) ≤ z := by
  by_cases hZero : copiedRows L=0
  · simp only [hZero,Nat.zero_mul,Nat.add_zero]
    omega
  · have hb:=copiedRows_bounds L
    have hRows : L.rowStart+copiedRows L ≤ L.rows := by omega
    have hm:=Nat.mul_le_mul_right (rowStride L) hRows
    dsimp only [destinationStart]
    rcases hz with hz|hz
    · left;omega
    · right;nlinarith

end NLAPolynomialTileAccumulateState
