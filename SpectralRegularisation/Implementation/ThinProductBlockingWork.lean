module

public import SpectralRegularisation.Implementation.StructuredInverseRecoveryWork

@[expose] public section

noncomputable section
namespace NLAThinProductBlocking
open Matrix
open scoped BigOperators

/-! Mathematical tile geometry for the source U*V materialization. Each tile
product will be refined to an actual fixed square-multiplication call. No
operational claim follows merely from this mathematical definition. -/

def leftTile {n w : ℕ} (U : Matrix (Fin n) (Fin w) ℂ) (block : ℕ) :
    Matrix (Fin w) (Fin w) ℂ := fun r t =>
  if h : block*w+r.val < n then U ⟨block*w+r.val,h⟩ t else 0

def rightTile {n w : ℕ} (V : Matrix (Fin w) (Fin n) ℂ) (block : ℕ) :
    Matrix (Fin w) (Fin w) ℂ := fun t c =>
  if h : block*w+c.val < n then V t ⟨block*w+c.val,h⟩ else 0

def tileProduct {n w : ℕ} (U : Matrix (Fin n) (Fin w) ℂ)
    (V : Matrix (Fin w) (Fin n) ℂ) (row column : ℕ) : Matrix (Fin w) (Fin w) ℂ :=
  leftTile U row*rightTile V column

def blockCount (n w : ℕ) : ℕ := (n+w-1)/w

theorem quotient_remainder_index (i w : ℕ) : i/w*w+i%w = i := by
  simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i w

theorem leftTile_entry {n w : ℕ} (U : Matrix (Fin n) (Fin w) ℂ) (hw : 0 < w)
    (i : Fin n) (t : Fin w) :
    leftTile U (i.val/w) ⟨i.val%w,Nat.mod_lt i.val hw⟩ t = U i t := by
  simp only [leftTile,quotient_remainder_index,i.isLt,dite_true]

theorem rightTile_entry {n w : ℕ} (V : Matrix (Fin w) (Fin n) ℂ) (hw : 0 < w)
    (j : Fin n) (t : Fin w) :
    rightTile V (j.val/w) t ⟨j.val%w,Nat.mod_lt j.val hw⟩ = V t j := by
  simp only [rightTile,quotient_remainder_index,j.isLt,dite_true]

theorem tileProduct_entry {n w : ℕ} (U : Matrix (Fin n) (Fin w) ℂ)
    (V : Matrix (Fin w) (Fin n) ℂ) (hw : 0 < w) (i j : Fin n) :
    tileProduct U V (i.val/w) (j.val/w)
      ⟨i.val%w,Nat.mod_lt i.val hw⟩ ⟨j.val%w,Nat.mod_lt j.val hw⟩ = (U*V) i j := by
  simp only [tileProduct,Matrix.mul_apply,leftTile_entry U hw,rightTile_entry V hw]

theorem zero_width_product (n : ℕ) (U : Matrix (Fin n) (Fin 0) ℂ)
    (V : Matrix (Fin 0) (Fin n) ℂ) : U*V = 0 := by
  ext i j
  simp [Matrix.mul_apply]

theorem blockCount_cover (n w : ℕ) (hw : 0 < w) : n ≤ blockCount n w*w := by
  have h := Nat.mod_add_div (n+w-1) w
  have hMod := Nat.mod_lt (n+w-1) hw
  have hPositive : 0 < n+w := by omega
  dsimp only [blockCount]
  rw [Nat.mul_comm w] at h
  omega

theorem blockCount_width_lt (n w : ℕ) (hw : 0 < w) : blockCount n w*w < n+w := by
  have h := Nat.div_mul_le_self (n+w-1) w
  dsimp only [blockCount]
  omega

theorem input_block_lt {n w : ℕ} (hw : 0 < w) (i : Fin n) : i.val/w < blockCount n w := by
  have hCover := blockCount_cover n w hw
  have hDiv := Nat.div_mul_le_self i.val w
  exact Nat.lt_of_mul_lt_mul_right (hDiv.trans_lt (i.isLt.trans_le hCover))

theorem blockCount_width_le_twice (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n) :
    blockCount n w*w ≤ 2*n := by
  have h := blockCount_width_lt n w hw
  omega

/-- Exactly the square-tile overhead used by a runtime grid of all pairs.
This count is a mathematical schedule bound, not a RAM execution theorem. -/
theorem tile_area_bound (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n) :
    blockCount n w*blockCount n w*(w*w) ≤ 4*(n*n) := by
  have h := Nat.mul_self_le_mul_self (blockCount_width_le_twice n w hw hwn)
  nlinarith only [h]

/-- Blocking converts an honest C*w^ω square-call bound into the source's
n²*w^(ω−2) factor. Per-tile O(w²) work is bounded by the preceding theorem. -/
theorem tile_power_bound (n w : ℕ) (ω : ℝ) (hw : 0 < w) (hwn : w ≤ n) :
    ((blockCount n w:ℕ):ℝ)^2*(w:ℝ)^ω ≤ 4*(n:ℝ)^2*(w:ℝ)^(ω-2) := by
  have hPositive : (0:ℝ) < w := by exact_mod_cast hw
  have hNonneg : (0:ℝ) ≤ blockCount n w*w := by positivity
  have hWidth : ((blockCount n w:ℕ):ℝ)*(w:ℝ) ≤ 2*(n:ℝ) := by
    exact_mod_cast blockCount_width_le_twice n w hw hwn
  have hSquare : (((blockCount n w:ℕ):ℝ)*(w:ℝ))^2 ≤ (2*(n:ℝ))^2 := by
    nlinarith only [hWidth,hNonneg]
  have hPower : (w:ℝ)^ω = (w:ℝ)^(2:ℝ)*(w:ℝ)^(ω-2) := by
    rw [←Real.rpow_add hPositive]
    congr 1
    ring
  calc
    ((blockCount n w:ℕ):ℝ)^2*(w:ℝ)^ω =
        (((blockCount n w:ℕ):ℝ)*(w:ℝ))^2*(w:ℝ)^(ω-2) := by rw [hPower,Real.rpow_two];ring
    _ ≤ (2*(n:ℝ))^2*(w:ℝ)^(ω-2) :=
      mul_le_mul_of_nonneg_right hSquare (Real.rpow_nonneg (by positivity) _)
    _ = 4*(n:ℝ)^2*(w:ℝ)^(ω-2) := by ring

end NLAThinProductBlocking
