module

public import SpectralRegularisation.Implementation.RootBatchProtectedMomentsForRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation
abbrev Field := ℕ × ℕ
def gatherSize (p : ℕ → ℕ) : List Field → ℕ
  | [] => 0
  | x :: xs => p x.2 + gatherSize p xs
def gathered (p : ℕ → ℕ) (v : ℕ → ℝ) : List Field → ℕ → (ℕ → ℝ) → Prop
  | [], _, _ => True
  | x :: xs, b, m => (∀ j, j < p x.2 → m (b+j) = v (p x.1+j)) ∧ gathered p v xs (b+p x.2) m

def compactFields : List Field := [(187170,194061),(187171,194062),(187173,194063),(187172,194064),
  (113711,194062),(113712,194064),(140017,194061),(187480,180000),(187481,180000)]
def publishedOffset (p : ℕ → ℕ) (key : ℕ) : List Field → ℕ
  | [] => 0
  | x :: xs => if x.1=key then 0 else p x.2 + publishedOffset p key xs
theorem gathered_inside {xs : List Field} {p : ℕ → ℕ} {a f : ℕ → ℝ} {B : ℕ}
    (h : gathered p a xs B f) (nodup : (xs.map Prod.fst).Nodup) {x : Field} (hx : x∈xs) (i : ℕ) (hi : i < p x.2) :
    f (B + publishedOffset p x.1 xs + i) = a (p x.1 + i) := by
  induction xs generalizing B with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,List.nodup_cons] at nodup
    rcases List.mem_cons.mp hx with eq | rest
    · subst x
      simpa [publishedOffset] using h.1 i hi
    · have ne : y.1≠x.1 := by
        intro eq
        apply nodup.1
        exact List.mem_map.mpr ⟨x,rest,eq.symm⟩
      simpa only [publishedOffset,if_neg ne,Nat.add_assoc] using ih h.2 nodup.2 rest
theorem offset_and_width {xs : List Field} {p : ℕ→ℕ} (distinct : (xs.map Prod.fst).Nodup) {x : Field} (h : x∈xs) :
    publishedOffset p x.1 xs + p x.2 ≤ gatherSize p xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp h with e|tail
    · subst x; simp [publishedOffset,gatherSize]
    · have ne : y.1≠x.1 := fun e =>distinct.1 (List.mem_map.mpr ⟨x,tail,e.symm⟩)
      simp only [publishedOffset,if_neg ne,gatherSize]
      have smaller:=ih distinct.2 tail;omega
end NLARootBatch.RankStorage
end
