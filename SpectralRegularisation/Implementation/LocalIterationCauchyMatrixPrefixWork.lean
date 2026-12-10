module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixSetupWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixEntryWork

@[expose] public section

/-! The written prefix of the actual entry-major J/J-prime arrays.
Only valid rectangular entry/query domains are asserted; every earlier
entry and the original source prefix survive later append/copy stages. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache
  NLALocalIterationCauchyMatrixSetup

structure Prefix (initial : MachineState) (e : ℕ) (t : MachineState) : Prop where
  values : ∀ α<leftRank initial,∀ β<rightRank initial,α*rightRank initial+β<e →
    ∀ j<queries initial,readComplex t.memory (frontier initial)
      (entryIndex (rightRank initial) (queries initial) α β j)=entryValue initial α β j
  derivatives : ∀ α<leftRank initial,∀ β<rightRank initial,α*rightRank initial+β<e →
    ∀ j<queries initial,readComplex t.memory
      (derivativeBase (order initial) (rightRank initial) (leftRank initial)
        (queries initial) (frontier initial))
      (entryIndex (rightRank initial) (queries initial) α β j)=entryDerivative initial α β j
  memory : ∀ x,x<frontier initial ∨ arenaAfter (order initial) (queries initial)
    (scratchBase (order initial) (rightRank initial) (leftRank initial)
      (queries initial) (frontier initial)) e ≤ x → t.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
    (i<112000 ∨ 113000 ≤ i) → t.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → t.registers i=initial.registers i

theorem Prefix.transport {initial before after : MachineState} {e : ℕ}
    (h : Prefix initial e before) (hm : after.memory=before.memory)
    (hi : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
      (i<112000 ∨ 113000 ≤ i) → after.indices i=before.indices i)
    (hr : ∀ i,32 ≤ i → after.registers i=before.registers i) :
    Prefix initial e after := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro α ha β hb he j hj
    rw [hm]
    exact h.values α ha β hb he j hj
  · intro α ha β hb he j hj
    rw [hm]
    exact h.derivatives α ha β hb he j hj
  · intro x hx
    exact (congrFun hm x).trans (h.memory x hx)
  · intro i hlo h99 hout
    exact (hi i hlo h99 hout).trans (h.indices i hlo h99 hout)
  · intro i hi
    exact (hr i hi).trans (h.registers i hi)

theorem initial_prefix (initial : MachineState) :
    Prefix initial 0 (prepared 0 1 initialAssignments initial) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro α ha β hb he
    omega
  · intro α ha β hb he
    omega
  · intro x hx
    exact congrFun (prepared_memory 0 1 initialAssignments initial) x
  · intro i hi h99 hout
    exact assignment_frame initialAssignments (by simp) {initial with pc:=0} i hi hout
  · intro i hi
    exact congrFun (prepared_registers 0 1 initialAssignments initial) i

theorem Prefix.prepared {initial t : MachineState} {e b next : ℕ}
    (h : Prefix initial e t) (args : List NLANaturalIndexCode.Assignment)
    (hArgs : args∈[initialAssignments,resetAssignments,advanceAssignments,outerAssignments,returnAssignments]) :
    Prefix initial e (prepared b next args t) :=
  h.transport (prepared_memory _ _ _ _)
    (fun i hi _ hout=>assignment_frame args hArgs {t with pc:=0} i hi hout)
    (fun i _=>congrFun (prepared_registers _ _ _ _) i)

theorem Prefix.pc {initial t : MachineState} {e pc : ℕ} (h : Prefix initial e t) :
    Prefix initial e {t with pc:=pc} :=
  h.transport rfl (fun _ _ _ _=>rfl) (fun _ _=>rfl)

end NLALocalIterationCauchyMatrixPrefix
end

