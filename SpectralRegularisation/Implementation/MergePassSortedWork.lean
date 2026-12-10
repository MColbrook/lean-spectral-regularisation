module

public import SpectralRegularisation.Implementation.MergePassWork
public import Mathlib.Tactic

@[expose] public section

/-! AI aligned-run semantics and logarithmic pass count for the exact adjacent
merge pass. No RAM trace/cost is asserted by these mathematical lemmas. -/
namespace NLAMergePassSorted
open NLAMergePass
variable {α : Type*} [LinearOrder α]

theorem take_clipped (w : ℕ) (xs : List α) : xs.take (min w xs.length)=xs.take w := by
  by_cases h : w≤xs.length
  · simp [min_eq_left h]
  · have hn : xs.length≤w := by omega
    simp [min_eq_right hn,List.take_of_length_le hn]

theorem drop_clipped (w : ℕ) (xs : List α) : xs.drop (min w xs.length)=xs.drop w := by
  by_cases h : w≤xs.length
  · simp [min_eq_left h]
  · have hn : xs.length≤w := by omega
    simp [min_eq_right hn,List.drop_eq_nil_of_le hn]

theorem mergePass_suffix_eq (w off : ℕ) (xs : List α) (hw : 0<w) (hoff : off<xs.length) :
    let mid:=min (off+w) xs.length
    let finish:=min (mid+w) xs.length
    mergePass w (xs.drop off)=
      List.merge ((xs.drop off).take (mid-off)) ((xs.drop mid).take (finish-mid))
        (fun u v=>decide (u≤v)) ++ mergePass w (xs.drop finish) := by
  let mid:=min (off+w) xs.length
  let finish:=min (mid+w) xs.length
  change mergePass w (xs.drop off)=
    List.merge ((xs.drop off).take (mid-off)) ((xs.drop mid).take (finish-mid))
      (fun u v=>decide (u≤v)) ++ mergePass w (xs.drop finish)
  have hy : xs.drop off≠[] := by
    intro h
    have hl:=congrArg List.length h
    simp only [List.length_drop,List.length_nil] at hl
    omega
  have hFirst : (xs.drop off).take w=(xs.drop off).take (mid-off) := by
    have he : mid-off=min w (xs.drop off).length := by dsimp [mid]; simp only [List.length_drop]; omega
    rw [he,take_clipped]
  have hMid : (xs.drop off).drop w=xs.drop mid := by
    rw [List.drop_drop]
    exact (drop_clipped (off+w) xs).symm
  have hSecond : ((xs.drop off).drop w).take w=(xs.drop mid).take (finish-mid) := by
    rw [hMid]
    have he : finish-mid=min w (xs.drop mid).length := by dsimp [finish]; simp only [List.length_drop]; omega
    rw [he,take_clipped]
  have hFinish : finish=min (off+(w+w)) xs.length := by dsimp [finish,mid]; omega
  have hTail : (xs.drop off).drop (w+w)=xs.drop finish := by
    rw [List.drop_drop,hFinish]
    exact (drop_clipped (off+(w+w)) xs).symm
  rw [mergePass_eq w _ hw hy,hFirst,hSecond,hTail]

theorem merged_head_length (w : ℕ) (xs : List α) :
    (List.merge (xs.take w) ((xs.drop w).take w) (fun u v=>decide (u≤v))).length=
      min (w+w) xs.length := by
  simp only [List.length_merge,List.length_take,List.length_drop]
  omega

theorem mergePass_take_pair (w : ℕ) (xs : List α) (hw : 0<w) :
    (mergePass w xs).take (w+w)=
      List.merge (xs.take w) ((xs.drop w).take w) (fun u v=>decide (u≤v)) := by
  by_cases hx : xs=[]
  · simp [hx,mergePass_nil]
  rw [mergePass_eq w xs hw hx]
  by_cases hn : w+w≤xs.length
  · have hm:=merged_head_length w xs
    rw [min_eq_left hn] at hm
    simpa only [hm] using (List.take_append_length (l₁:=List.merge (xs.take w) ((xs.drop w).take w) (fun u v=>decide (u≤v)))
      (l₂:=mergePass w (xs.drop (w+w))))
  · have hd : xs.drop (w+w)=[] := List.drop_eq_nil_of_le (by omega)
    rw [hd,mergePass_nil,List.append_nil]
    apply List.take_of_length_le
    rw [merged_head_length]
    exact min_le_left _ _

theorem mergePass_drop_pair (w : ℕ) (xs : List α) (hw : 0<w) :
    (mergePass w xs).drop (w+w)=mergePass w (xs.drop (w+w)) := by
  by_cases hx : xs=[]
  · simp [hx,mergePass_nil]
  rw [mergePass_eq w xs hw hx]
  by_cases hn : w+w≤xs.length
  · have hm:=merged_head_length w xs
    rw [min_eq_left hn] at hm
    simpa only [hm] using (List.drop_append_length (l₁:=List.merge (xs.take w) ((xs.drop w).take w) (fun u v=>decide (u≤v)))
      (l₂:=mergePass w (xs.drop (w+w))))
  · have hd : xs.drop (w+w)=[] := List.drop_eq_nil_of_le (by omega)
    rw [hd,mergePass_nil,List.append_nil]
    apply List.drop_eq_nil_of_le
    rw [merged_head_length]
    exact min_le_left _ _

theorem mergePass_drop_blocks (w k : ℕ) (xs : List α) (hw : 0<w) :
    (mergePass w xs).drop (k*(w+w))=mergePass w (xs.drop (k*(w+w))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (mergePass w xs).drop ((k+1)*(w+w))=
          ((mergePass w xs).drop (k*(w+w))).drop (w+w) := by rw [List.drop_drop]; congr 1; ring
      _=(mergePass w (xs.drop (k*(w+w)))).drop (w+w) := by rw [ih]
      _=mergePass w ((xs.drop (k*(w+w))).drop (w+w)) := mergePass_drop_pair _ _ hw
      _=mergePass w (xs.drop ((k+1)*(w+w))) := by rw [List.drop_drop]; congr 2; ring

theorem mergePass_aligned_slice (w k : ℕ) (xs : List α) (hw : 0<w) :
    ((mergePass w xs).drop (k*(w+w))).take (w+w)=
      List.merge ((xs.drop (k*(w+w))).take w)
        (((xs.drop (k*(w+w))).drop w).take w) (fun u v=>decide (u≤v)) := by
  rw [mergePass_drop_blocks w k xs hw,mergePass_take_pair w _ hw]

def RunsSorted (w : ℕ) (xs : List α) : Prop :=
  ∀ k : ℕ, ((xs.drop (k*w)).take w).Pairwise (· ≤ ·)

theorem runsSorted_one (xs : List α) : RunsSorted 1 xs := by
  intro k
  cases h : xs.drop (k*1) with
  | nil => simp
  | cons a L => simp

theorem mergePass_runsSorted (w : ℕ) (xs : List α) (hw : 0<w) (h : RunsSorted w xs) :
    RunsSorted (w+w) (mergePass w xs) := by
  intro k
  rw [mergePass_aligned_slice w k xs hw]
  have hA : ((xs.drop (k*(w+w))).take w).Pairwise (· ≤ ·) := by
    simpa only [show k*(w+w)=(2*k)*w by ring] using h (2*k)
  have hB : (((xs.drop (k*(w+w))).drop w).take w).Pairwise (· ≤ ·) := by
    simpa only [List.drop_drop,show k*(w+w)+w=(2*k+1)*w by ring] using h (2*k+1)
  exact hA.merge hB

theorem runsSorted_of_width_ge (w : ℕ) (xs : List α) (h : RunsSorted w xs)
    (hw : xs.length≤w) : xs.Pairwise (· ≤ ·) := by
  have h0:=h 0
  simpa only [Nat.zero_mul,List.drop_zero,List.take_of_length_le hw] using h0

def sortPasses : ℕ → List α → List α
  | 0,xs => xs
  | n+1,xs => mergePass (2^n) (sortPasses n xs)

theorem sortPasses_perm (n : ℕ) (xs : List α) : (sortPasses n xs).Perm xs := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (mergePass_perm _ _).trans ih

theorem sortPasses_length (n : ℕ) (xs : List α) : (sortPasses n xs).length=xs.length :=
  (sortPasses_perm n xs).length_eq

theorem sortPasses_runsSorted (n : ℕ) (xs : List α) : RunsSorted (2^n) (sortPasses n xs) := by
  induction n with
  | zero => simpa only [pow_zero,sortPasses] using runsSorted_one xs
  | succ n ih =>
    have h:=mergePass_runsSorted (2^n) (sortPasses n xs) (by positivity) ih
    simpa only [sortPasses,pow_succ,show 2^n+2^n=2^n*2 by ring] using h

theorem sortPasses_sorted (n : ℕ) (xs : List α) (hn : xs.length≤2^n) :
    (sortPasses n xs).Pairwise (· ≤ ·) :=
  runsSorted_of_width_ge (2^n) _ (sortPasses_runsSorted n xs) (by simpa only [sortPasses_length] using hn)

theorem sortPasses_eq_mergeSort (n : ℕ) (xs : List α) (hn : xs.length≤2^n) :
    sortPasses n xs=xs.mergeSort (fun u v=>decide (u≤v)) := by
  exact ((sortPasses_perm n xs).trans (List.mergeSort_perm xs _).symm).eq_of_pairwise'
    (sortPasses_sorted n xs hn) (List.pairwise_mergeSort' (· ≤ ·) xs)

theorem clog_passes_suffice (xs : List α) :
    sortPasses (Nat.clog 2 xs.length) xs=xs.mergeSort (fun u v=>decide (u≤v)) := by
  apply sortPasses_eq_mergeSort
  exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl

end NLAMergePassSorted
