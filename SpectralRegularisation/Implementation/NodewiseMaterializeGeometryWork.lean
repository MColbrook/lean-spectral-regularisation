module

public import SpectralRegularisation.Implementation.NodewiseMaterializeProgramWork

@[expose] public section

noncomputable section
namespace NLANodewiseMaterializeGeometry
open DeterministicSpectralRegularisation NLANodewiseQuotient NLANodewiseMaterializeProgram

def inputWord (s : MachineState) (a : ℕ) : Prop :=
  (s.indices 20 ≤ a ∧ a < s.indices 20+2*(s.indices 0*s.indices 0)) ∨
  (s.indices 21 ≤ a ∧ a < s.indices 21+2*s.indices 0) ∨
  (s.indices 22 ≤ a ∧ a < s.indices 22+2*s.indices 0)

def outputWord (s : MachineState) (a : ℕ) : Prop :=
  s.indices 23 ≤ a ∧ a < s.indices 23+2*(s.indices 0*s.indices 0)

def separated (s : MachineState) : Prop := ∀ a, inputWord s a → ¬outputWord s a

def nodesApart (s : MachineState) : Prop :=
  ∀ i < s.indices 0, ∀ j < s.indices 0,
    complexWord s.memory (s.indices 21+2*i) ≠ complexWord s.memory (s.indices 22+2*j)

def fixedIndices (s t : MachineState) : Prop :=
  t.indices 0 = s.indices 0 ∧ t.indices 20 = s.indices 20 ∧
    t.indices 21 = s.indices 21 ∧ t.indices 22 = s.indices 22 ∧ t.indices 23 = s.indices 23

theorem inputWord_transfer (s t : MachineState) (h : fixedIndices s t) (a : ℕ) :
    inputWord t a ↔ inputWord s a := by
  rcases h with ⟨h0,h20,h21,h22,h23⟩
  simp only [inputWord,h0,h20,h21,h22]

theorem outputWord_transfer (s t : MachineState) (h : fixedIndices s t) (a : ℕ) :
    outputWord t a ↔ outputWord s a := by
  rcases h with ⟨h0,h20,h21,h22,h23⟩
  simp only [outputWord,h0,h23]

theorem separated_transfer (s t : MachineState) (h : fixedIndices s t) (hs : separated s) :
    separated t := by
  intro a ha hout
  exact hs a ((inputWord_transfer s t h a).mp ha) ((outputWord_transfer s t h a).mp hout)

theorem nodesApart_transfer (s t : MachineState) (h : fixedIndices s t)
    (hm : ∀ a, inputWord s a → t.memory a = s.memory a) (ha : nodesApart s) :
    nodesApart t := by
  rcases h with ⟨h0,h20,h21,h22,h23⟩
  intro i hi j hj
  rw [h0] at hi hj
  have hA0 := hm (s.indices 21+2*i) (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have hA1 := hm (s.indices 21+2*i+1) (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have hB0 := hm (s.indices 22+2*j) (Or.inr (Or.inr ⟨by omega,by omega⟩))
  have hB1 := hm (s.indices 22+2*j+1) (Or.inr (Or.inr ⟨by omega,by omega⟩))
  simpa only [complexWord,h21,h22,hA0,hA1,hB0,hB1] using ha i hi j hj

theorem body_fixed (s : MachineState) : fixedIndices s (bodyResult s) := by
  exact ⟨body_indices s 0 (by decide),body_indices s 20 (by decide),
    body_indices s 21 (by decide),body_indices s 22 (by decide),body_indices s 23 (by decide)⟩

theorem cell_lt (n i j : ℕ) (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have hMul := Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
  nlinarith

theorem body_memory_frame (s : MachineState) (hTwo : s.indices 7 = 2)
    (hi : s.indices 4 < s.indices 0) (hj : s.indices 5 < s.indices 0)
    (a : ℕ) (ha : ¬outputWord s a) : (bodyResult s).memory a = s.memory a := by
  have hCell := cell_lt (s.indices 0) (s.indices 4) (s.indices 5) hi hj
  have h0 : a ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5) := by
    intro heq;apply ha;rw [heq];constructor <;> omega
  have h1 : a ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)+1 := by
    intro heq;apply ha;rw [heq];constructor <;> omega
  rw [body_memory s hTwo]
  simp only [Function.update_of_ne h1,Function.update_of_ne h0]

theorem body_input_frame (s : MachineState) (hTwo : s.indices 7 = 2)
    (hi : s.indices 4 < s.indices 0) (hj : s.indices 5 < s.indices 0)
    (hSep : separated s) (a : ℕ) (ha : inputWord s a) :
    (bodyResult s).memory a = s.memory a :=
  body_memory_frame s hTwo hi hj a (hSep a ha)

theorem body_nodesApart (s : MachineState) (hTwo : s.indices 7 = 2)
    (hi : s.indices 4 < s.indices 0) (hj : s.indices 5 < s.indices 0)
    (hSep : separated s) (ha : nodesApart s) : nodesApart (bodyResult s) :=
  nodesApart_transfer s (bodyResult s) (body_fixed s) (body_input_frame s hTwo hi hj hSep) ha

theorem body_stored_cell (s : MachineState) (hTwo : s.indices 7 = 2) :
    complexWord (bodyResult s).memory (s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)) =
      complexWord s.memory (s.indices 20+2*(s.indices 4*s.indices 0+s.indices 5)) /
        (complexWord s.memory (s.indices 21+2*s.indices 4)-
          complexWord s.memory (s.indices 22+2*s.indices 5)) := by
  rw [body_memory s hTwo]
  apply Complex.ext <;> simp [complexWord]

end NLANodewiseMaterializeGeometry
