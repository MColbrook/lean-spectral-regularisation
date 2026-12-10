module

public import SpectralRegularisation.Implementation.LocalIterationCauchyPointDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyPointCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationCauchyPointProgram

structure Cache (m r s V D B : ℕ) (t : MachineState) : Prop where
  queries : t.indices 113100=m
  leftRank : t.indices 113101=s
  rightRank : t.indices 113102=r
  values : t.indices 113103=V
  derivatives : t.indices 113104=D
  arena : t.indices 113105=B
  valueBase : t.indices 113106=NLALocalIterationCauchyPointProgram.valueBase m B
  derivativeBase : t.indices 113107=NLALocalIterationCauchyPointProgram.derivativeBase m r s B
  finalEnd : t.indices 113108=NLALocalIterationCauchyPointProgram.finalEnd m r s B
  zero : t.indices 113109=0
  two : t.indices 113110=2
  entries : t.indices 113111=NLALocalIterationCauchyPointProgram.entries r s

theorem Cache.transfer {m r s V D B : ℕ} {t u : MachineState}
    (h : Cache m r s V D B t)
    (hi : ∀ i,113100 ≤ i → i<113200 → u.indices i=t.indices i) :
    Cache m r s V D B u :=
  ⟨(hi _ (by decide) (by decide)).trans h.queries,
    (hi _ (by decide) (by decide)).trans h.leftRank,
    (hi _ (by decide) (by decide)).trans h.rightRank,
    (hi _ (by decide) (by decide)).trans h.values,
    (hi _ (by decide) (by decide)).trans h.derivatives,
    (hi _ (by decide) (by decide)).trans h.arena,
    (hi _ (by decide) (by decide)).trans h.valueBase,
    (hi _ (by decide) (by decide)).trans h.derivativeBase,
    (hi _ (by decide) (by decide)).trans h.finalEnd,
    (hi _ (by decide) (by decide)).trans h.zero,
    (hi _ (by decide) (by decide)).trans h.two,
    (hi _ (by decide) (by decide)).trans h.entries⟩

theorem assignment_frame (args : List Assignment)
    (ha : args=secondAssignments ∨ args=returnAssignments)
    (t : MachineState) (i : ℕ) (hi : 42110 ≤ i) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl <;> simp [secondAssignments,returnAssignments,destination] <;> omega

theorem save_values (t : MachineState) :
    Cache (t.indices 0) (t.indices 2) (t.indices 1) (t.indices 15) (t.indices 16)
      (t.indices 31) (run saveAssignments t) ∧
    NLAOrdinaryRectangularTransposeData.Inputs (entries (t.indices 2) (t.indices 1))
      (t.indices 0) (t.indices 15) (valueBase (t.indices 0) (t.indices 31))
      (run saveAssignments t) := by
  constructor <;> constructor <;>
    simp [run,saveAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      valueBase,derivativeBase,finalEnd,entries,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem second_values {m r s V D B : ℕ} {t : MachineState} (h : Cache m r s V D B t) :
    Cache m r s V D B (run secondAssignments t) ∧
    NLAOrdinaryRectangularTransposeData.Inputs (entries r s) m D
      (NLALocalIterationCauchyPointProgram.derivativeBase m r s B) (run secondAssignments t) := by
  constructor
  · exact h.transfer (fun i hi _=>assignment_frame _ (Or.inl rfl) t i (by omega))
  · constructor <;>
      simp [run,secondAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
        h.entries,h.queries,h.derivatives,h.derivativeBase,h.zero]

theorem return_values {m r s V D B : ℕ} {t : MachineState} (h : Cache m r s V D B t) :
    (run returnAssignments t).indices 0=m ∧ (run returnAssignments t).indices 1=s ∧
    (run returnAssignments t).indices 2=r ∧
    (run returnAssignments t).indices 15=NLALocalIterationCauchyPointProgram.valueBase m B ∧
    (run returnAssignments t).indices 16=NLALocalIterationCauchyPointProgram.derivativeBase m r s B ∧
    (run returnAssignments t).indices 17=NLALocalIterationCauchyPointProgram.finalEnd m r s B ∧
    (run returnAssignments t).indices 31=NLALocalIterationCauchyPointProgram.finalEnd m r s B := by
  simp [run,returnAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
    h.queries,h.leftRank,h.rightRank,h.valueBase,h.derivativeBase,h.finalEnd,h.zero]

theorem inputs_pc {rows cols source output : ℕ} {t : MachineState}
    (h : NLAOrdinaryRectangularTransposeData.Inputs rows cols source output t) (pc : ℕ) :
    NLAOrdinaryRectangularTransposeData.Inputs rows cols source output {t with pc:=pc} :=
  ⟨h.rowCount,h.columnCount,h.sourceBase,h.outputBase⟩

theorem layout_bounds (m r s B : ℕ) :
    B ≤ valueBase m B ∧
      valueBase m B+2*entries r s*m=derivativeBase m r s B ∧
      derivativeBase m r s B+2*entries r s*m=finalEnd m r s B := by
  refine ⟨?_,rfl,rfl⟩
  unfold valueBase
  omega

end NLALocalIterationCauchyPointCache
end

