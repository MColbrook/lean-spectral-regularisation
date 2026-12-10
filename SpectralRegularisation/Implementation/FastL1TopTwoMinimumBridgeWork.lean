module

public import SpectralRegularisation.Implementation.FastL1TopTwoQueryCorrectWork

@[expose] public section

/-! Logical minimum semantics of the actual flagged result. These helper
contracts consume the constructed node invariant, not a raw-input oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoMinimumBridge
open DeterministicSpectralRegularisation NLAFastL1TopTwo NLAFastL1TopTwoCellData
  NLAFastL1TopTwoQueryMachine NLAFastL1TopTwoQueryCorrect

def MinimumValue (s : MachineState) (f : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  (s.registers 10=0 ∧ S=∅) ∨
  (s.registers 10=1 ∧ ∃ j∈S,s.registers 11=f j ∧ ∀ k∈S,f j ≤ f k)

theorem value_minimum (s : MachineState) (f : ℕ → ℝ) (S : Finset ℕ) (a : Option ℕ)
    (hValue : Value s f a) (hMin : Minimum f S a) : MinimumValue s f S := by
  cases a with
  | none => exact Or.inl ⟨hValue,hMin⟩
  | some j => exact Or.inr ⟨hValue.1,j,hMin.1,hValue.2,hMin.2⟩

theorem query_minimum_correct (s : MachineState) (hp : s.pc=0) (base : ℕ)
    (f : ℕ → ℝ) (q : ℕ) (S : Finset ℕ) (first second : Option ℕ)
    (hB : s.indices 114410=base) (hQ : s.registers 7=(q:ℝ))
    (hData : Cell s.memory base f first second) (hBest : BestTwo f S first second) :
    ∃ ticks final,execute queryProgram ticks s=some final ∧ Halted queryProgram final ∧
      MinimumValue final f (S.erase q) ∧ final.memory=s.memory ∧
      (∀ i,i<114421 ∨ 114429 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,12 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 18 := by
  obtain ⟨t,final,he,hh,hVal,hMem,hI,hR,ht⟩:=
    queryProgram_correct s hp base f q first second hB hQ hData
  exact ⟨t,final,he,hh,value_minimum final f (S.erase q) (without first second q)
    hVal (without_minimum hBest q),hMem,hI,hR,ht⟩

end NLAFastL1TopTwoMinimumBridge
end
