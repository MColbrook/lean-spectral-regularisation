module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationCauchyEntryProgram NLALocalIterationCauchyEntryData

/-- Only the actual outer-loop metadata and internally installed literals. -/
structure Cache (initial t : MachineState) : Prop where
  metadata : ∀ i,112600 ≤ i → i ≤ 112612 → t.indices i=initial.indices i
  zero : t.indices 112699=0
  two : t.indices 112698=2

theorem Cache.transfer {initial t u : MachineState} (h : Cache initial t)
    (hi : ∀ i,112600 ≤ i → i<112700 → u.indices i=t.indices i) :
    Cache initial u :=
  ⟨fun i hlo hhi=>(hi i hlo (by omega)).trans (h.metadata i hlo hhi),
    (hi _ (by decide) (by decide)).trans h.zero,
    (hi _ (by decide) (by decide)).trans h.two⟩

theorem Cache.initial_reset_pc {initial t : MachineState} {pc : ℕ}
    (h : Cache {initial with pc:=pc} t) : Cache initial t :=
  ⟨h.metadata,h.zero,h.two⟩

theorem metadata_frame (args : List Assignment)
    (hargs : ∀ a∈args,destination a<112600 ∨ 112620 ≤ destination a)
    (t : MachineState) (i : ℕ) (hi : 112600 ≤ i) (hj : i ≤ 112612) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  intro a ha he
  have h:=hargs a ha
  omega

theorem Cache.after_setup {initial t : MachineState} (h : Cache initial t)
    (args : List Assignment)
    (hargs : ∀ a∈args,(destination a<112600 ∨ 112620 ≤ destination a) ∧
      destination a ≠ 112698 ∧ destination a ≠ 112699) :
    Cache initial (run args t) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    exact (metadata_frame args (fun a ha=>(hargs a ha).1) t i hi hj).trans (h.metadata i hi hj)
  · exact (run_index_outside args t 112699 (fun a ha he=>(hargs a ha).2.2 he.symm)).trans h.zero
  · exact (run_index_outside args t 112698 (fun a ha he=>(hargs a ha).2.1 he.symm)).trans h.two

theorem scalar_values (t : MachineState) :
    Cache t (run scalarAssignments t) ∧
    (run scalarAssignments t).indices 0=order t ∧
    (run scalarAssignments t).indices 1=queries t ∧
    (run scalarAssignments t).indices 15=poleSource t ∧
    (run scalarAssignments t).indices 16=leftSource t+2*(order t*leftRow t) ∧
    (run scalarAssignments t).indices 17=rightSource t+2*(order t*rightRow t) ∧
    (run scalarAssignments t).indices 18=querySource t ∧
    (run scalarAssignments t).indices 31=NLALocalIterationCauchyEntryData.frontier t := by
  constructor
  · constructor
    · intro i hi hj
      exact metadata_frame scalarAssignments (by simp [scalarAssignments,destination]) t i hi hj
    all_goals simp [run,scalarAssignments,applyAssignment,destination,NLANaturalIndexCode.value]
  · simp [run,scalarAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      order,queries,poleSource,leftSource,rightSource,querySource,
      NLALocalIterationCauchyEntryData.frontier,leftRow,rightRow,Nat.mul_comm,Nat.add_comm]

theorem value_copy_values {initial t : MachineState} (h : Cache initial t)
    (V D F : ℕ) (hv : t.indices 15=V) (hd : t.indices 16=D) (hf : t.indices 17=F) :
    Cache initial (run valueCopyAssignments t) ∧
    (run valueCopyAssignments t).indices 112620=D ∧
    (run valueCopyAssignments t).indices 112621=F ∧
    (run valueCopyAssignments t).indices 0=queries initial ∧
    (run valueCopyAssignments t).indices 15=V ∧
    (run valueCopyAssignments t).indices 16=valueTarget initial := by
  constructor
  · exact h.after_setup _ (by simp [valueCopyAssignments,destination])
  · have hm:=h.metadata 112603 (by decide) (by decide)
    have ht:=h.metadata 112609 (by decide) (by decide)
    simp [run,valueCopyAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      hv,hd,hf,h.zero,hm,ht,queries,valueTarget]

theorem derivative_copy_values {initial t : MachineState} (h : Cache initial t)
    (D F : ℕ) (hd : t.indices 112620=D) (hf : t.indices 112621=F) :
    Cache initial (run derivativeCopyAssignments t) ∧
    (run derivativeCopyAssignments t).indices 112620=D ∧
    (run derivativeCopyAssignments t).indices 112621=F ∧
    (run derivativeCopyAssignments t).indices 0=queries initial ∧
    (run derivativeCopyAssignments t).indices 15=D ∧
    (run derivativeCopyAssignments t).indices 16=derivativeTarget initial := by
  constructor
  · exact h.after_setup _ (by simp [derivativeCopyAssignments,destination])
  · have hm:=h.metadata 112603 (by decide) (by decide)
    have ht:=h.metadata 112610 (by decide) (by decide)
    simp [run,derivativeCopyAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      hd,hf,h.zero,hm,ht,queries,derivativeTarget]

theorem return_values {initial t : MachineState} (h : Cache initial t)
    (F : ℕ) (hf : t.indices 112621=F) : (run returnAssignments t).indices 17=F := by
  simp [run,returnAssignments,applyAssignment,destination,NLANaturalIndexCode.value,h.zero,hf]

theorem assignment_frame (args : List Assignment)
    (hargs : args=scalarAssignments ∨ args=valueCopyAssignments ∨
      args=derivativeCopyAssignments ∨ args=returnAssignments)
    (t : MachineState) (i : ℕ) (hi : 42110 ≤ i) (hout : i<112620 ∨ 112700 ≤ i) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  rcases hargs with rfl|rfl|rfl|rfl <;>
    simp [scalarAssignments,valueCopyAssignments,derivativeCopyAssignments,returnAssignments,destination] <;> omega

end NLALocalIterationCauchyEntryCache
end

