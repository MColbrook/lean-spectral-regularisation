module

/- Horizontal index translation preserves the exact monotone hull scan.
   Reuses ROOT's previously checked geometric/word insertion definitions;
   this is mathematical interpretation, not an added machine instruction. -/
public import SpectralRegularisation.Implementation.HullWordStackWork

@[expose] public section

noncomputable section
namespace NLAHullIndexShift
open NLAUpperHullGeometry NLAHullWordStack

def shift (k : ℕ) (v : ℕ × ℝ) : ℕ × ℝ := (k+v.1,v.2)

theorem removable_shift (k : ℕ) (a b c : Vertex) :
    removable (shift k a) (shift k b) (shift k c) ↔ removable a b c := by
  simp [removable,shift,Nat.cast_add]

theorem edgeBreak_shift (k : ℕ) (a b : Vertex) : edgeBreak (shift k a) (shift k b) = edgeBreak a b := by
  simp [edgeBreak,shift,Nat.cast_add]

theorem width_shift (k : ℕ) (a b : ℕ × ℝ) : (shift k b).1-(shift k a).1 = b.1-a.1 := by
  simp only [shift,Prod.fst]
  omega

theorem toLogVertex_shift (k : ℕ) (v : WordVertex) : toLogVertex (shift k v) = shift k (toLogVertex v) := rfl

theorem insertWord_shift (k : ℕ) (stack : List WordVertex) (v : WordVertex) :
    insertWord (stack.map (shift k)) (shift k v) = (insertWord stack v).map (shift k) := by
  induction stack with
  | nil => simp [insertWord]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertWord]
    | cons a rest =>
      simp only [List.map_cons]
      conv_lhs => rw [insertWord]
      conv_rhs => rw [insertWord]
      have hIff : removable (toLogVertex (shift k a)) (toLogVertex (shift k b)) (toLogVertex (shift k v)) ↔
          removable (toLogVertex a) (toLogVertex b) (toLogVertex v) := by
        simpa only [toLogVertex_shift] using removable_shift k (toLogVertex a) (toLogVertex b) (toLogVertex v)
      by_cases h : removable (toLogVertex a) (toLogVertex b) (toLogVertex v)
      · simpa only [if_pos (hIff.mpr h),if_pos h,List.map_cons] using ih
      · simpa only [if_neg (mt hIff.mp h),if_neg h,List.map_cons]

theorem scanWords_shift (k : ℕ) (points stack : List WordVertex) :
    scanWords (points.map (shift k)) (stack.map (shift k)) = (scanWords points stack).map (shift k) := by
  induction points generalizing stack with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons,scanWords,insertWord_shift]
    exact ih (insertWord stack v)

theorem insertVertex_shift (k : ℕ) (stack : List Vertex) (v : Vertex) :
    insertVertex (stack.map (shift k)) (shift k v) = (insertVertex stack v).map (shift k) := by
  induction stack with
  | nil => simp [insertVertex]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertVertex]
    | cons a rest =>
      simp only [List.map_cons]
      conv_lhs => rw [insertVertex]
      conv_rhs => rw [insertVertex]
      by_cases h : removable a b v
      · simpa only [if_pos ((removable_shift k a b v).mpr h),if_pos h,List.map_cons] using ih
      · simpa only [if_neg (mt (removable_shift k a b v).mp h),if_neg h,List.map_cons]

theorem scanHull_shift (k : ℕ) (points stack : List Vertex) :
    scanHull (points.map (shift k)) (stack.map (shift k)) = (scanHull points stack).map (shift k) := by
  induction points generalizing stack with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons,scanHull,insertVertex_shift]
    exact ih (insertVertex stack v)

end NLAHullIndexShift
end
