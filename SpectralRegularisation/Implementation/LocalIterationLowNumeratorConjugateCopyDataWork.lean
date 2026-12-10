module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorConjugateCopyProgramWork

@[expose] public section

/-! Raw internal conjugate/copy ABI, retaining every zero/overlap case.
Its temporary116xxx fields are excluded until the full factor's actual
saved restoration; the original factor core uses119093 and above. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorConjugateCopyData
open DeterministicSpectralRegularisation NLAPolynomialDegree

def Protected (i : ℕ) : Prop := (119050 <= i ∧ i <= 119053) ∨ i=119090
def Outside (i : ℕ) : Prop := 59700 <= i ∧ (i < 119050 ∨ 119093 <= i) ∧ (i < 116060 ∨ 116093 <= i)

structure Inputs (count S T D : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 119050=count
  source_eq : s.indices 119051=S
  temporary_eq : s.indices 119052=T
  destination_eq : s.indices 119053=D

structure Cache (count S T D : ℕ) (s : MachineState) : Prop extends Inputs count S T D s where
  zero : s.indices 119090=0

structure Result (count S T D : ℕ) (initial final : MachineState) : Prop where
  words : ∀ k : ℕ,k < count → readComplex final.memory D k=star (readComplex initial.memory S k)
  memory : ∀ a,(a < T ∨ T+2*count <= a) → (a < D ∨ D+2*count <= a) → final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i
  inputs : Inputs count S T D final

theorem Cache.transfer {count S T D : ℕ} {before after : MachineState} (h : Cache count S T D before)
    (hi : ∀ i,Protected i → after.indices i=before.indices i) : Cache count S T D after :=
  ⟨⟨(hi _ (by unfold Protected;omega)).trans h.count_eq,
    (hi _ (by unfold Protected;omega)).trans h.source_eq,
    (hi _ (by unfold Protected;omega)).trans h.temporary_eq,
    (hi _ (by unfold Protected;omega)).trans h.destination_eq⟩,
    (hi _ (by unfold Protected;omega)).trans h.zero⟩

end NLALocalIterationLowNumeratorConjugateCopyData
end
