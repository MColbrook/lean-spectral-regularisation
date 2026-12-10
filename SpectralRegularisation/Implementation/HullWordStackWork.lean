module

public import SpectralRegularisation.Implementation.UpperHullGeometryWork

@[expose] public section

noncomputable section

namespace NLAHullWordStack

open NLAUpperHullGeometry

/-- Physical vertex data: exact natural abscissa and a positive norm-square
    word. Positivity is an invariant, rather than extra stored proof data. -/
abbrev WordVertex := ℕ × ℝ

def toLogVertex (v : WordVertex) : Vertex := (v.1,Real.log v.2/2)

def insertWord (stack : List WordVertex) (v : WordVertex) : List WordVertex := by
  classical
  exact match stack with
  | b :: a :: rest =>
    if removable (toLogVertex a) (toLogVertex b) (toLogVertex v)
      then insertWord (a :: rest) v else v :: b :: a :: rest
  | _ => v :: stack
termination_by stack.length

theorem insertWord_log_image (stack : List WordVertex) (v : WordVertex) :
    (insertWord stack v).map toLogVertex = insertVertex (stack.map toLogVertex) (toLogVertex v) := by
  induction stack with
  | nil => simp [insertWord,insertVertex]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertWord,insertVertex]
    | cons a rest =>
      rw [insertWord]
      split_ifs with h
      · rw [ih]
        simp [List.map_cons,insertVertex,h]
      · simp [List.map_cons,insertVertex,h]

theorem insertWord_contains (stack : List WordVertex) (v a : WordVertex)
    (ha : a ∈ insertWord stack v) : a = v ∨ a ∈ stack := by
  induction stack with
  | nil => simpa [insertWord] using ha
  | cons b tail ih =>
    cases tail with
    | nil => simpa [insertWord] using ha
    | cons c rest =>
      rw [insertWord] at ha
      split_ifs at ha with h
      · rcases ih ha with he|hm
        · exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem b hm)
      · simpa using ha

theorem insertWord_positive (stack : List WordVertex) (v : WordVertex)
    (hStack : ∀ a ∈ stack, 0 < a.2) (hv : 0 < v.2) :
    ∀ a ∈ insertWord stack v, 0 < a.2 := by
  intro a ha
  rcases insertWord_contains stack v a ha with rfl|hm
  · exact hv
  · exact hStack a hm

theorem insertWord_length_le (stack : List WordVertex) (v : WordVertex) :
    (insertWord stack v).length ≤ stack.length+1 := by
  induction stack with
  | nil => simp [insertWord]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertWord]
    | cons a rest =>
      rw [insertWord]
      split_ifs with h
      · have := ih
        simp only [List.length_cons] at *
        omega
      · simp

theorem insertWord_envelope (stack : List WordVertex) (v : WordVertex) (base t : ℝ) :
    envelope base ((insertWord stack v).map toLogVertex) t =
      max (lineValue (toLogVertex v) t) (envelope base (stack.map toLogVertex) t) := by
  rw [insertWord_log_image]
  exact insertVertex_envelope _ _ base t

theorem insertWord_ordered (stack : List WordVertex) (v : WordVertex)
    (hStack : stack.Pairwise (fun b a => a.1 < b.1)) (hAbove : ∀ a ∈ stack, a.1 < v.1) :
    (insertWord stack v).Pairwise (fun b a => a.1 < b.1) := by
  have hGeom := insertVertex_ordered (stack.map toLogVertex) (toLogVertex v)
    (by simpa [List.pairwise_map,toLogVertex] using hStack)
    (by intro a ha; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha; exact hAbove w hw)
  rw [← insertWord_log_image] at hGeom
  simpa [List.pairwise_map,toLogVertex] using hGeom

def scanWords : List WordVertex → List WordVertex → List WordVertex
  | [],stack => stack
  | v :: rest,stack => scanWords rest (insertWord stack v)

theorem scanWords_log_image (points stack : List WordVertex) :
    (scanWords points stack).map toLogVertex = scanHull (points.map toLogVertex) (stack.map toLogVertex) := by
  induction points generalizing stack with
  | nil => rfl
  | cons v rest ih =>
    simpa [scanWords,scanHull,insertWord_log_image] using ih (insertWord stack v)

theorem scanWords_length_balance (points stack : List WordVertex) :
    (scanWords points stack).length+scanPops (points.map toLogVertex) (stack.map toLogVertex) =
      stack.length+points.length := by
  have h := scan_length_balance (points.map toLogVertex) (stack.map toLogVertex)
  rw [← scanWords_log_image] at h
  simpa only [List.length_map] using h

/-- Stack head is physically last: ascending abscissae in ordinary paired
    words. No natural-memory read or real-to-index oracle is part of this spec. -/
def StackRep (memory : ℕ → ℝ) (base : ℕ) : List WordVertex → Prop
  | [] => True
  | v :: tail => StackRep memory base tail ∧
      memory (base+2*tail.length) = (v.1 : ℝ) ∧ memory (base+2*tail.length+1) = v.2

theorem stackRep_congr (memory memory' : ℕ → ℝ) (base : ℕ) (stack : List WordVertex)
    (hRep : StackRep memory base stack)
    (hMemory : ∀ a, base ≤ a → a < base+2*stack.length → memory' a = memory a) :
    StackRep memory' base stack := by
  induction stack with
  | nil => trivial
  | cons v tail ih =>
    have hTail : StackRep memory' base tail :=
      ih hRep.1 (by intro a ha hl; exact hMemory a ha (by simp only [List.length_cons] at *; omega))
    refine ⟨hTail,?_,?_⟩
    · exact (hMemory _ (by omega) (by simp only [List.length_cons]; omega)).trans hRep.2.1
    · exact (hMemory _ (by omega) (by simp only [List.length_cons]; omega)).trans hRep.2.2

def pushedMemory (memory : ℕ → ℝ) (base : ℕ) (stack : List WordVertex) (v : WordVertex) : ℕ → ℝ :=
  Function.update (Function.update memory (base+2*stack.length) (v.1 : ℝ))
    (base+2*stack.length+1) v.2

theorem stackRep_push (memory : ℕ → ℝ) (base : ℕ) (stack : List WordVertex) (v : WordVertex)
    (hRep : StackRep memory base stack) :
    StackRep (pushedMemory memory base stack v) base (v :: stack) := by
  have hOld : StackRep (pushedMemory memory base stack v) base stack :=
    stackRep_congr memory _ base stack hRep (by
      intro a ha hl
      simp [pushedMemory,Function.update_of_ne (by omega : a ≠ base+2*stack.length),
        Function.update_of_ne (by omega : a ≠ base+2*stack.length+1)])
  refine ⟨hOld,?_,?_⟩
  · simp [pushedMemory,show base+2*stack.length ≠ base+2*stack.length+1 by omega]
  · simp [pushedMemory]

theorem pushedMemory_frame (memory : ℕ → ℝ) (base : ℕ) (stack : List WordVertex) (v : WordVertex)
    (a : ℕ) (ha : a < base+2*stack.length ∨ base+2*stack.length+2 ≤ a) :
    pushedMemory memory base stack v a = memory a := by
  simp [pushedMemory,Function.update_of_ne (by omega : a ≠ base+2*stack.length),
    Function.update_of_ne (by omega : a ≠ base+2*stack.length+1)]

end NLAHullWordStack

end
