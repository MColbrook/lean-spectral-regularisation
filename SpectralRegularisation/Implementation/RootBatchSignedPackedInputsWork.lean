module

public import SpectralRegularisation.Implementation.RootBatchFirstCountedSignsWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignQueryWork

@[expose] public section

/-! Obtain the integer inputs of the prepared radix query from the
unscaled sign words of the executed sign selector. The adjacent nominal
directions are the very same integers divided by the dyadic denominator. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential

def rawSignBase (right : Bool) (n : ℕ) (a : MachineState) := a.indices 31+
  (if right then outerSignBase (a.indices 107700) n else twoPassLeftBase (a.indices 107700) n)
def nominalSignBase (right : Bool) (n : ℕ) (a : MachineState) := a.indices 31+
  (if right then scaledOutputBase (a.indices 107700) n+n else scaledOutputBase (a.indices 107700) n)

def integerSign (x : ℝ) : ℤ := if x=1 then 1 else -1

theorem integer_sign (x : ℝ) (h : x=1 ∨ x= -1) :
    x=(integerSign x:ℝ) ∧ -1 ≤ integerSign x ∧ integerSign x≤1 := by
  rcases h with rfl|rfl <;> norm_num [integerSign]

theorem signed_query_inputs {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (ticks : ℕ) (h : Signed p D z a f ticks) :
    ∃ k,scalingWitness true n k ∧ ∀ side : Bool,∃ σ : ℕ→ℤ,∀ j<n,
      -1≤σ j ∧ σ j≤1 ∧ f.memory (rawSignBase side n a+j)=(σ j:ℝ) ∧
        f.memory (nominalSignBase side n a+j)=(σ j:ℝ)/(scalingDenominator true n k:ℝ) := by
  obtain ⟨_,_,k,logic,_,rel,_,_,s⟩:=h
  refine ⟨k,s.witness,?_⟩
  intro side
  let σ:=fun j=>integerSign (f.memory (rawSignBase side n a+j))
  refine ⟨σ,?_⟩
  intro j hj
  have raw : f.memory (rawSignBase side n a+j)=1 ∨ f.memory (rawSignBase side n a+j)= -1 := by
    cases side
    · simpa only [rawSignBase,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,rel.memory] using s.leftSigns j hj
    · simpa only [rawSignBase,↓reduceIte,Nat.add_assoc,rel.memory] using s.rightSigns j hj
  obtain ⟨value,small,big⟩:=integer_sign _ raw
  refine ⟨small,big,value,?_⟩
  change _=(integerSign _:ℝ)/_
  rw [←value]
  cases side
  · simpa only [rawSignBase,nominalSignBase,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,rel.memory] using s.scaled.left j hj
  · simpa only [rawSignBase,nominalSignBase,↓reduceIte,Nat.add_assoc,rel.memory] using s.scaled.right j hj

end NLARootBatch.Gather
end
