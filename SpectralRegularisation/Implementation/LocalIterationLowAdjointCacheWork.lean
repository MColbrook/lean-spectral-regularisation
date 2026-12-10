module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual cache transport and exact Nat equations for the linear gather
and conjugation calls. Temporary116xxx writes stay explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowAdjointProgram NLALocalIterationLowAdjointData

theorem Cache.transfer {rows cols S T D t : ℕ} {s v : MachineState}
    (h : Cache rows cols S T D t s) (hi : ∀ i,Protected i → v.indices i=s.indices i) :
    Cache rows cols S T D t v :=
  ⟨⟨(hi _ (by unfold Protected;decide)).trans h.rows,
      (hi _ (by unfold Protected;decide)).trans h.cols,
      (hi _ (by unfold Protected;decide)).trans h.source,
      (hi _ (by unfold Protected;decide)).trans h.buffer,
      (hi _ (by unfold Protected;decide)).trans h.output⟩,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two⟩

theorem gather_protected (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run gatherAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [gatherAssignments,destination]
  unfold Protected at hi
  omega

theorem gather_outside (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run gatherAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [gatherAssignments,destination]
  unfold Outside at hi
  omega

theorem conjugate_protected (s : MachineState) (i : ℕ) (hi : 119000 <= i) :
    (run conjugateAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [conjugateAssignments,destination]
  omega

theorem conjugate_outside (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run conjugateAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [conjugateAssignments,destination]
  unfold Outside at hi
  omega

theorem gather_safe : NLANaturalIndexSSA.Safe gatherAssignments := by decide

theorem gather_equations (s : MachineState) : ∀ a∈gatherAssignments,
    (run gatherAssignments s).indices (destination a)=value a (run gatherAssignments s).indices :=
  NLANaturalIndexSSA.run_equations gatherAssignments gather_safe s

theorem gather_values {rows cols S T D t : ℕ} {s : MachineState} (h : Cache rows cols S T D t s) :
    Cache rows cols S T D t (run gatherAssignments s) ∧
    (run gatherAssignments s).indices 0=rows ∧ (run gatherAssignments s).indices 1=1 ∧
    (run gatherAssignments s).indices 2=cols ∧ (run gatherAssignments s).indices 3=1 ∧
    (run gatherAssignments s).indices 15=S+2*t ∧ (run gatherAssignments s).indices 16=T ∧
    (run gatherAssignments s).indices 119057=D+2*(t*rows) := by
  let a:=run gatherAssignments s
  have ha : Cache rows cols S T D t a:=Cache.transfer h (gather_protected s)
  have h0 : a.indices 119066=2*t := by
    have e:=gather_equations s (.mul 119066 119055 119092) (by simp [gatherAssignments])
    change a.indices 119066=a.indices 119055*a.indices 119092 at e
    rw [ha.counter,ha.two] at e
    exact e.trans (by ring)
  have h1 : a.indices 119056=S+2*t := by
    have e:=gather_equations s (.add 119056 119052 119066) (by simp [gatherAssignments])
    change a.indices 119056=a.indices 119052+a.indices 119066 at e
    rwa [ha.source,h0] at e
  have h2 : a.indices 119067=t*rows := by
    have e:=gather_equations s (.mul 119067 119055 119050) (by simp [gatherAssignments])
    change a.indices 119067=a.indices 119055*a.indices 119050 at e
    rwa [ha.counter,ha.rows] at e
  have h3 : a.indices 119068=2*(t*rows) := by
    have e:=gather_equations s (.mul 119068 119067 119092) (by simp [gatherAssignments])
    change a.indices 119068=a.indices 119067*a.indices 119092 at e
    rw [h2,ha.two] at e
    exact e.trans (by ring)
  have h4 : a.indices 119057=D+2*(t*rows) := by
    have e:=gather_equations s (.add 119057 119054 119068) (by simp [gatherAssignments])
    change a.indices 119057=a.indices 119054+a.indices 119068 at e
    rwa [ha.output,h3] at e
  refine ⟨ha,?_,gather_equations s (.literal 1 1) (by simp [gatherAssignments]),?_,
    gather_equations s (.literal 3 1) (by simp [gatherAssignments]),?_,?_,h4⟩
  · have e:=gather_equations s (.add 0 119050 119090) (by simp [gatherAssignments])
    change a.indices 0=a.indices 119050+a.indices 119090 at e
    simpa only [ha.rows,ha.zero,Nat.add_zero] using e
  · have e:=gather_equations s (.add 2 119051 119090) (by simp [gatherAssignments])
    change a.indices 2=a.indices 119051+a.indices 119090 at e
    simpa only [ha.cols,ha.zero,Nat.add_zero] using e
  · have e:=gather_equations s (.add 15 119056 119090) (by simp [gatherAssignments])
    change a.indices 15=a.indices 119056+a.indices 119090 at e
    simpa only [h1,ha.zero,Nat.add_zero] using e
  · have e:=gather_equations s (.add 16 119053 119090) (by simp [gatherAssignments])
    change a.indices 16=a.indices 119053+a.indices 119090 at e
    simpa only [ha.buffer,ha.zero,Nat.add_zero] using e

theorem conjugate_values {rows cols S T D t : ℕ} {s : MachineState}
    (h : Cache rows cols S T D t s) (hd : s.indices 119057=D+2*(t*rows)) :
    NLALocalIterationMixedMomentConjugateData.Cache rows T (D+2*(t*rows)) (run conjugateAssignments s) ∧
    (run conjugateAssignments s).indices 116070=0 := by
  constructor
  · constructor <;> simp [conjugateAssignments,run,applyAssignment,value,destination,h.rows,h.buffer,h.zero,hd]
  · simp [conjugateAssignments,run,applyAssignment,value,destination]

end NLALocalIterationLowAdjointCache
end
