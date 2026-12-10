module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixLayoutWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual immutable outer metadata, runtime counters, reserved output
offsets and append-only scratch frontier. This cache is constructed by the
ordinary setup and preserved by the checked entry caller. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram

structure Cache (initial : MachineState) (α β e : ℕ) (t : MachineState) : Prop where
  count : t.indices 112600=NLALocalIterationCauchyWeightsData.order initial
  rightRank : t.indices 112601=NLALocalIterationCauchyWeightsData.rightRank initial
  leftRank : t.indices 112602=NLALocalIterationCauchyWeightsData.leftRank initial
  queries : t.indices 112603=NLALocalIterationCauchyWeightsData.queries initial
  poles : t.indices 112604=initial.indices 15
  right : t.indices 112605=NLALocalIterationCauchyWeightsData.rightSource initial
  left : t.indices 112606=NLALocalIterationCauchyWeightsData.leftSource initial
  query : t.indices 112607=initial.indices 18
  arena : t.indices 112608=arenaAfter (NLALocalIterationCauchyWeightsData.order initial) (NLALocalIterationCauchyWeightsData.queries initial)
    (scratchBase (NLALocalIterationCauchyWeightsData.order initial) (NLALocalIterationCauchyWeightsData.rightRank initial) (NLALocalIterationCauchyWeightsData.leftRank initial) (NLALocalIterationCauchyWeightsData.queries initial) (NLALocalIterationCauchyWeightsData.frontier initial)) e
  value : t.indices 112609=NLALocalIterationCauchyWeightsData.frontier initial+2*NLALocalIterationCauchyWeightsData.queries initial*e
  derivative : t.indices 112610=derivativeBase (NLALocalIterationCauchyWeightsData.order initial) (NLALocalIterationCauchyWeightsData.rightRank initial) (NLALocalIterationCauchyWeightsData.leftRank initial) (NLALocalIterationCauchyWeightsData.queries initial)
    (NLALocalIterationCauchyWeightsData.frontier initial)+2*NLALocalIterationCauchyWeightsData.queries initial*e
  leftRow : t.indices 112611=α
  rightRow : t.indices 112612=β
  valueBase : t.indices 112880=NLALocalIterationCauchyWeightsData.frontier initial
  derivativeBase : t.indices 112882=NLALocalIterationCauchyMatrixData.derivativeBase (NLALocalIterationCauchyWeightsData.order initial) (NLALocalIterationCauchyWeightsData.rightRank initial)
    (NLALocalIterationCauchyWeightsData.leftRank initial) (NLALocalIterationCauchyWeightsData.queries initial) (NLALocalIterationCauchyWeightsData.frontier initial)
  scratchBase : t.indices 112883=NLALocalIterationCauchyMatrixData.scratchBase (NLALocalIterationCauchyWeightsData.order initial) (NLALocalIterationCauchyWeightsData.rightRank initial)
    (NLALocalIterationCauchyWeightsData.leftRank initial) (NLALocalIterationCauchyWeightsData.queries initial) (NLALocalIterationCauchyWeightsData.frontier initial)
  entries : t.indices 112885=NLALocalIterationCauchyWeightsData.rightRank initial*NLALocalIterationCauchyWeightsData.leftRank initial
  outputStride : t.indices 112886=2*NLALocalIterationCauchyWeightsData.queries initial
  rowStride : t.indices 112887=2*NLALocalIterationCauchyWeightsData.order initial
  completed : t.indices 112888=e
  zero : t.indices 112890=0
  one : t.indices 112891=1
  two : t.indices 112892=2

def ProtectedIndex (i : ℕ) : Prop :=
  (112600 ≤ i ∧ i ≤ 112612) ∨ (112880 ≤ i ∧ i<112900)

theorem Cache.transfer {initial t u : MachineState} {α β e : ℕ}
    (h : Cache initial α β e t)
    (hf : ∀ i,ProtectedIndex i → u.indices i=t.indices i) :
    Cache initial α β e u :=
  ⟨(hf 112600 (by unfold ProtectedIndex;decide)).trans h.count,
    (hf 112601 (by unfold ProtectedIndex;decide)).trans h.rightRank,
    (hf 112602 (by unfold ProtectedIndex;decide)).trans h.leftRank,
    (hf 112603 (by unfold ProtectedIndex;decide)).trans h.queries,
    (hf 112604 (by unfold ProtectedIndex;decide)).trans h.poles,
    (hf 112605 (by unfold ProtectedIndex;decide)).trans h.right,
    (hf 112606 (by unfold ProtectedIndex;decide)).trans h.left,
    (hf 112607 (by unfold ProtectedIndex;decide)).trans h.query,
    (hf 112608 (by unfold ProtectedIndex;decide)).trans h.arena,
    (hf 112609 (by unfold ProtectedIndex;decide)).trans h.value,
    (hf 112610 (by unfold ProtectedIndex;decide)).trans h.derivative,
    (hf 112611 (by unfold ProtectedIndex;decide)).trans h.leftRow,
    (hf 112612 (by unfold ProtectedIndex;decide)).trans h.rightRow,
    (hf 112880 (by unfold ProtectedIndex;decide)).trans h.valueBase,
    (hf 112882 (by unfold ProtectedIndex;decide)).trans h.derivativeBase,
    (hf 112883 (by unfold ProtectedIndex;decide)).trans h.scratchBase,
    (hf 112885 (by unfold ProtectedIndex;decide)).trans h.entries,
    (hf 112886 (by unfold ProtectedIndex;decide)).trans h.outputStride,
    (hf 112887 (by unfold ProtectedIndex;decide)).trans h.rowStride,
    (hf 112888 (by unfold ProtectedIndex;decide)).trans h.completed,
    (hf 112890 (by unfold ProtectedIndex;decide)).trans h.zero,
    (hf 112891 (by unfold ProtectedIndex;decide)).trans h.one,
    (hf 112892 (by unfold ProtectedIndex;decide)).trans h.two⟩

theorem Cache.initial_reset_pc {initial t : MachineState} {α β e pc : ℕ}
    (h : Cache {initial with pc:=pc} α β e t) : Cache initial α β e t :=
  ⟨h.count,h.rightRank,h.leftRank,h.queries,h.poles,h.right,h.left,h.query,h.arena,h.value,h.derivative,h.leftRow,h.rightRow,h.valueBase,h.derivativeBase,h.scratchBase,h.entries,h.outputStride,h.rowStride,h.completed,h.zero,h.one,h.two⟩

theorem initial_safe : NLANaturalIndexSSA.Safe initialAssignments := by decide

theorem initial_destination_bound : ∀ a∈initialAssignments,
    112600 ≤ destination a ∧ destination a<112900 := by decide

theorem initial_frame (t : MachineState) (i : ℕ) (hi : i<112600 ∨ 112900 ≤ i) :
    (run initialAssignments t).indices i=t.indices i := by
  apply run_index_outside
  intro a ha he
  have h:=initial_destination_bound a ha
  omega

theorem initial_equations (t : MachineState) :
    ∀ a∈initialAssignments,(run initialAssignments t).indices (destination a)=
      value a (run initialAssignments t).indices :=
  NLANaturalIndexSSA.run_equations initialAssignments initial_safe t

theorem initial_zero (t : MachineState) : (run initialAssignments t).indices 112890=0 := by
  have h:=initial_equations t (.literal 112890 0) (by simp [initialAssignments])
  exact h

theorem initial_copy (t : MachineState) (d source : ℕ)
    (hmem : Assignment.add d source 112890∈initialAssignments)
    (hSource : source<112600 ∨ 112900 ≤ source) :
    (run initialAssignments t).indices d=t.indices source := by
  have h:=initial_equations t (.add d source 112890) hmem
  change (run initialAssignments t).indices d=
    (run initialAssignments t).indices source+(run initialAssignments t).indices 112890 at h
  rwa [initial_frame t source hSource,initial_zero,Nat.add_zero] at h

end NLALocalIterationCauchyMatrixCache
end

