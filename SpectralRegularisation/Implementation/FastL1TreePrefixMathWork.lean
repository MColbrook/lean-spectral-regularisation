module

public import SpectralRegularisation.Implementation.FastL1TreeInsertMetadataWork

@[expose] public section

/-! Exact key-prefix sets in the constructed complete tree. Ordering is
derived from the actual record sorter, with equal keys all retained. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixMath
open NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeNodes
  NLAFastL1KeyLabelOrder

def prefixRanks (xs : List Record) (row h : ℕ) (q : ℝ) : Finset ℕ:=
  (leaves xs.length row h).filter (fun i=>key (xs.getD i defaultRecord) ≤ q)

def prefixLabels (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ) (q : ℝ) : Finset ℕ:=
  (prefixRanks xs row h q).image labels

def lastRank (xs : List Record) (row h : ℕ) : ℕ:=min xs.length ((row+1)*2^h)-1

theorem key_mono (xs : List Record) (hOrder : xs.Pairwise Earlier) (i j : ℕ)
    (hi : i<xs.length) (hj : j<xs.length) (hij : i ≤ j) :
    key (xs.getD i defaultRecord) ≤ key (xs.getD j defaultRecord) :=
  before_key_le _ _ ((before_iff_rank_le xs hOrder i j defaultRecord hi hj).mpr hij)

theorem lastRank_mem (xs : List Record) (row h : ℕ) (hStart : row*2^h<xs.length) :
    lastRank xs row h∈leaves xs.length row h := by
  have hp:=power_positive h
  have hEnd : (row+1)*2^h=row*2^h+2^h:=by ring
  have hLow : row*2^h+1 ≤ min xs.length ((row+1)*2^h):=le_min (by omega) (by rw [hEnd];omega)
  have hL:=Nat.min_le_left xs.length ((row+1)*2^h)
  have hR:=Nat.min_le_right xs.length ((row+1)*2^h)
  apply (mem_leaves _ _ _ _).mpr
  dsimp only [lastRank]
  rw [hEnd] at hR
  omega

theorem le_lastRank (xs : List Record) (row h g : ℕ) (hg : g∈leaves xs.length row h) :
    g ≤ lastRank xs row h := by
  have hG:=(mem_leaves _ _ _ _).mp hg
  have hEnd : (row+1)*2^h=row*2^h+2^h:=by ring
  have hLe : g+1 ≤ min xs.length ((row+1)*2^h):=le_min (by omega) (by rw [hEnd];omega)
  dsimp only [lastRank]
  omega

theorem prefix_empty (xs : List Record) (row h : ℕ) (q : ℝ) (hStart : xs.length ≤ row*2^h) :
    prefixRanks xs row h q=∅ := by
  ext g
  constructor
  · intro hg
    have hG:=(mem_leaves _ _ _ _).mp (Finset.mem_filter.mp hg).1
    exact False.elim (by omega)
  · intro hg
    exact False.elim (by simpa using hg)

theorem prefix_full (xs : List Record) (hOrder : xs.Pairwise Earlier) (row h : ℕ) (q : ℝ)
    (hStart : row*2^h<xs.length) (hMax : key (xs.getD (lastRank xs row h) defaultRecord) ≤ q) :
    prefixRanks xs row h q=leaves xs.length row h := by
  have hLast:=(mem_leaves _ _ _ _).mp (lastRank_mem xs row h hStart)
  ext g
  constructor
  · exact fun hg=>(Finset.mem_filter.mp hg).1
  · intro hg
    have hG:=(mem_leaves _ _ _ _).mp hg
    exact Finset.mem_filter.mpr ⟨hg,(key_mono xs hOrder g _ hG.1 hLast.1 (le_lastRank xs row h g hg)).trans hMax⟩

theorem right_prefix_empty (xs : List Record) (hOrder : xs.Pairwise Earlier) (row h : ℕ) (q : ℝ)
    (hStart : (2*row)*2^h<xs.length)
    (hAbove : q<key (xs.getD (lastRank xs (2*row) h) defaultRecord)) :
    prefixRanks xs (2*row+1) h q=∅ := by
  have hLastMem:=lastRank_mem xs (2*row) h hStart
  have hLast:=(mem_leaves _ _ _ _).mp hLastMem
  ext g
  constructor
  · intro hg
    obtain ⟨hMember,hKey⟩:=Finset.mem_filter.mp hg
    have hG:=(mem_leaves _ _ _ _).mp hMember
    have hLt:=siblings_ordered xs.length row h _ g hLastMem hMember
    have hMono:=key_mono xs hOrder _ g hLast.1 hG.1 hLt.le
    exact False.elim (by linarith)
  · intro hg
    exact False.elim (by simpa using hg)

theorem prefix_partition (xs : List Record) (row h : ℕ) (q : ℝ) :
    prefixRanks xs row (h+1) q=prefixRanks xs (2*row) h q ∪ prefixRanks xs (2*row+1) h q := by
  simp only [prefixRanks,leaves_partition,Finset.filter_union]

theorem labels_partition (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ) (q : ℝ) :
    prefixLabels xs row (h+1) labels q=
      prefixLabels xs (2*row) h labels q ∪ prefixLabels xs (2*row+1) h labels q := by
  simp only [prefixLabels,prefix_partition,Finset.image_union]

end NLAFastL1TreePrefixMath
end
