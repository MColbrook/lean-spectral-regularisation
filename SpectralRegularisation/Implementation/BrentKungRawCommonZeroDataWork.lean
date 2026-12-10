module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroSaturationCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroData
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroSetup

structure Cache (NW NV NF wbase vbase fbase B md mb dd db workBase : ℕ)
    (s : MachineState) : Prop extends Inputs NW NV NF wbase vbase fbase B s where
  m_degree : s.indices 29100=md
  m_base : s.indices 29101=mb
  m_count : s.indices 29102=md+1
  d_count : s.indices 29104=dd+1
  d_base : s.indices 29105=db
  work_base : s.indices 29107=workBase

theorem cache_of_frame (NW NV NF wbase vbase fbase B md mb dd db workBase : ℕ)
    (s t : MachineState) (h : Cache NW NV NF wbase vbase fbase B md mb dd db workBase s)
    (hFrame : ∀ i,29000 ≤ i → i ≤ 29107 → t.indices i=s.indices i) :
    Cache NW NV NF wbase vbase fbase B md mb dd db workBase t := by
  exact ⟨inputs_of_frame _ _ _ _ _ _ _ s t h.toInputs (fun i hi hu=>hFrame i hi (by omega)),
    (hFrame _ (by decide) (by decide)).trans h.m_degree,
    (hFrame _ (by decide) (by decide)).trans h.m_base,
    (hFrame _ (by decide) (by decide)).trans h.m_count,
    (hFrame _ (by decide) (by decide)).trans h.d_count,
    (hFrame _ (by decide) (by decide)).trans h.d_base,
    (hFrame _ (by decide) (by decide)).trans h.work_base⟩

theorem common_values (power NW NV NF wbase vbase fbase B md mb dd db workBase : ℕ)
    (s : MachineState) (h : Inputs NW NV NF wbase vbase fbase B s)
    (hCount : s.indices 0=md+1) (hDegree : s.indices 1=md) (hBase : s.indices 16=mb)
    (hDCount : s.indices 27105=dd+1) (hDBase : s.indices 27106=db) (hFront : s.indices 17=workBase) :
    Cache NW NV NF wbase vbase fbase B md mb dd db workBase
      (prepared power 2 3 commonAssignments s) ∧
    NLABrentKungCommonZeroSetup.Inputs NF dd fbase db workBase
      (prepared power 2 3 commonAssignments s) := by
  constructor
  · refine ⟨setup_inputs_frame power 2 3 NW NV NF wbase vbase fbase B commonAssignments s h ?_,?_,?_,?_,?_,?_,?_⟩
    · simp [commonAssignments,destination]
    all_goals simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      commonAssignments,run,applyAssignment,value,destination,hCount,hDegree,hBase,hDCount,hDBase,hFront]
  · constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      commonAssignments,run,applyAssignment,value,destination,hCount,hDegree,hBase,hDCount,hDBase,hFront,
      h.numerator_count,h.numerator]

theorem finish_values (NW NV NF wbase vbase fbase B md mb dd db workBase front flag : ℕ)
    (s : MachineState) (h : Cache NW NV NF wbase vbase fbase B md mb dd db workBase s)
    (hFront : s.indices 18=front) (hFlag : s.indices 28090=flag) :
    (run finishAssignments s).indices 0=md+1 ∧
    (run finishAssignments s).indices 1=md ∧
    (run finishAssignments s).indices 16=mb ∧
    (run finishAssignments s).indices 17=front ∧
    (run finishAssignments s).indices 18=B ∧
    (run finishAssignments s).indices 19=flag ∧
    (run finishAssignments s).indices 20=dd+1 ∧
    (run finishAssignments s).indices 21=db := by
  simp [finishAssignments,run,applyAssignment,value,destination,
    h.m_count,h.m_degree,h.m_base,h.arena,h.d_count,h.d_base,hFront,hFlag]

end NLABrentKungRawCommonZeroData
end
