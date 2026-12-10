module

public import SpectralRegularisation.Implementation.RectangularTileMachineWork

@[expose] public section

noncomputable section
namespace NLARectangularTileGeometry
open DeterministicSpectralRegularisation NLARectangularTileMachine

def address (base stride row column : ℕ) : ℕ := base+2*(row*stride+column)

def readCell (memory : ℕ → ℝ) (base stride row column : ℕ) : ℂ :=
  ⟨memory (address base stride row column),memory (address base stride row column+1)⟩

theorem rectangular_index_lt (rows columns row column : ℕ) (hr : row < rows) (hc : column < columns) :
    row*columns+column < rows*columns := by
  have h := Nat.mul_le_mul_right columns (show row+1 ≤ rows by omega)
  nlinarith only [h,hc]

theorem address_word_bounds (base rows columns row column bit : ℕ)
    (hr : row < rows) (hc : column < columns) (hBit : bit < 2) :
    base ≤ address base columns row column+bit ∧
      address base columns row column+bit < base+2*rows*columns := by
  have h := rectangular_index_lt rows columns row column hr hc
  dsimp only [address]
  constructor
  · omega
  · nlinarith only [h,hBit]

theorem rectangular_index_injective (stride r₁ c₁ r₂ c₂ : ℕ) (hc₁ : c₁ < stride) (hc₂ : c₂ < stride)
    (h : r₁*stride+c₁ = r₂*stride+c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hm := Nat.mul_le_mul_right stride (show r₁+1 ≤ r₂ by omega)
      nlinarith only [hm,hc₁,h,Nat.zero_le c₂]
    · have hm := Nat.mul_le_mul_right stride (show r₂+1 ≤ r₁ by omega)
      nlinarith only [hm,hc₂,h,Nat.zero_le c₁]
  exact ⟨hr,by subst r₂;omega⟩

theorem address_word_injective (base stride r₁ c₁ bit₁ r₂ c₂ bit₂ : ℕ)
    (hc₁ : c₁ < stride) (hc₂ : c₂ < stride) (hb₁ : bit₁ < 2) (hb₂ : bit₂ < 2)
    (h : address base stride r₁ c₁+bit₁ = address base stride r₂ c₂+bit₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ bit₁ = bit₂ := by
  have hIndex : r₁*stride+c₁ = r₂*stride+c₂ := by dsimp only [address] at h;omega
  have hPair := rectangular_index_injective stride r₁ c₁ r₂ c₂ hc₁ hc₂ hIndex
  refine ⟨hPair.1,hPair.2,?_⟩
  dsimp only [address] at h
  omega

theorem distinct_cell_words (base stride row column r₁ c₁ r₂ c₂ bit₁ bit₂ : ℕ)
    (hc₁ : column+c₁ < stride) (hc₂ : column+c₂ < stride) (hb₁ : bit₁ < 2) (hb₂ : bit₂ < 2)
    (hDifferent : r₁ ≠ r₂ ∨ c₁ ≠ c₂) :
    address base stride (row+r₁) (column+c₁)+bit₁ ≠ address base stride (row+r₂) (column+c₂)+bit₂ := by
  intro h
  have hPair := address_word_injective base stride (row+r₁) (column+c₁) bit₁
    (row+r₂) (column+c₂) bit₂ hc₁ hc₂ hb₁ hb₂ h
  omega

theorem body_frame_whole_destination (s : MachineState) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2)
    (x : ℕ) (hx : x < s.indices 16 ∨ s.indices 16+2*s.indices 24*s.indices 25 ≤ x) :
    (bodyResult s).memory x = s.memory x := by
  apply body_memory_outside s hOne hTwo x
  intro hD
  have h := address_word_bounds (s.indices 16) (s.indices 24) (s.indices 25)
    (s.indices 26+s.indices 1) (s.indices 27+s.indices 2) 0 hD.1 hD.2 (by decide)
  have h' := address_word_bounds (s.indices 16) (s.indices 24) (s.indices 25)
    (s.indices 26+s.indices 1) (s.indices 27+s.indices 2) 1 hD.1 hD.2 (by decide)
  change x ≠ address (s.indices 16) (s.indices 25) (s.indices 26+s.indices 1) (s.indices 27+s.indices 2) ∧
    x ≠ address (s.indices 16) (s.indices 25) (s.indices 26+s.indices 1) (s.indices 27+s.indices 2)+1
  omega

end NLARectangularTileGeometry
