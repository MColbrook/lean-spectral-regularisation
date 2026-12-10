module

public import SpectralRegularisation.Implementation.PhaseTwinEvaluationProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseTwinEvaluationProgram
open NLAMultipointAllocationResult

structure Inputs (N Q m ps qs nodes B M : ℕ) (s : MachineState) : Prop where
  pCount : s.indices 40200=N
  qCount : s.indices 40201=Q
  count : s.indices 40202=m
  pSource : s.indices 40203=ps
  qSource : s.indices 40204=qs
  nodes : s.indices 40205=nodes
  arena : s.indices 40206=B
  trials : s.indices 40207=M

structure Constants (k : ℕ) (s : MachineState) : Prop where
  zero : s.indices 40220=0
  two : s.indices 40221=2
  four : s.indices 40226=4
  factor : s.indices 40222=134*k+24

theorem inputs_at_pc {N Q m ps qs nodes B M : ℕ} {s : MachineState}
    (h : Inputs N Q m ps qs nodes B M s) (pc : ℕ) :
    Inputs N Q m ps qs nodes B M {s with pc:=pc} :=
  ⟨h.pCount,h.qCount,h.count,h.pSource,h.qSource,h.nodes,h.arena,h.trials⟩

theorem constants_at_pc {k : ℕ} {s : MachineState} (h : Constants k s) (pc : ℕ) :
    Constants k {s with pc:=pc} := ⟨h.zero,h.two,h.four,h.factor⟩

theorem inputs_transfer (N Q m ps qs nodes B M : ℕ) (s t : MachineState)
    (h : Inputs N Q m ps qs nodes B M s)
    (hf : ∀ i : ℕ,40200 ≤ i → i ≤ 40207 → t.indices i=s.indices i) :
    Inputs N Q m ps qs nodes B M t := by
  constructor
  · exact (hf 40200 (by decide) (by decide)).trans h.pCount
  · exact (hf 40201 (by decide) (by decide)).trans h.qCount
  · exact (hf 40202 (by decide) (by decide)).trans h.count
  · exact (hf 40203 (by decide) (by decide)).trans h.pSource
  · exact (hf 40204 (by decide) (by decide)).trans h.qSource
  · exact (hf 40205 (by decide) (by decide)).trans h.nodes
  · exact (hf 40206 (by decide) (by decide)).trans h.arena
  · exact (hf 40207 (by decide) (by decide)).trans h.trials

theorem constants_transfer (k : ℕ) (s t : MachineState) (h : Constants k s)
    (hf : ∀ i : ℕ,40220 ≤ i → t.indices i=s.indices i) : Constants k t :=
  ⟨(hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.two,
    (hf _ (by decide)).trans h.four,(hf _ (by decide)).trans h.factor⟩

theorem inputs_run (k N Q m ps qs nodes B M : ℕ) (s : MachineState)
    (h : Inputs N Q m ps qs nodes B M s) (a : List Assignment)
    (ha : a=pAssignments k ∨ a=qAssignments ∨ a=trialAssignments) :
    Inputs N Q m ps qs nodes B M (run a s) := by
  apply inputs_transfer N Q m ps qs nodes B M s _ h
  intro i hlo hhi
  apply run_index_outside
  rcases ha with rfl|rfl|rfl <;>
    simp [pAssignments,qAssignments,trialAssignments,destination] <;> omega

theorem p_ready (k N Q m ps qs nodes B M : ℕ) (s : MachineState)
    (h : Inputs N Q m ps qs nodes B M s) :
    Constants k (run (pAssignments k) s) ∧
      (run (pAssignments k) s).indices 0=N ∧ (run (pAssignments k) s).indices 1=m ∧
      (run (pAssignments k) s).indices 15=ps ∧ (run (pAssignments k) s).indices 16=nodes ∧
      (run (pAssignments k) s).indices 17=B := by
  constructor
  · constructor <;> simp [pAssignments,run,applyAssignment,destination,value]
  · simp [pAssignments,run,applyAssignment,destination,value,h.pCount,h.count,h.pSource,h.nodes,h.arena]

theorem q_ready (k N Q m ps qs nodes B M : ℕ) (s : MachineState)
    (h : Inputs N Q m ps qs nodes B M s) (hc : Constants k s)
    (ho : s.indices 2636=outputBase k m B) (hw : s.indices 2616=compactFront k m B)
    (hl : s.indices 2605=2^Nat.clog 2 m) :
    (run qAssignments s).indices 40210=outputBase k m B ∧
      (run qAssignments s).indices 40211=arenaEnd k N m B ∧
      (run qAssignments s).indices 0=Q ∧ (run qAssignments s).indices 1=m ∧
      (run qAssignments s).indices 15=qs ∧ (run qAssignments s).indices 16=nodes ∧
      (run qAssignments s).indices 17=arenaEnd k N m B := by
  simp [qAssignments,run,applyAssignment,destination,value,h.pCount,h.qCount,h.count,
    h.qSource,h.nodes,hc.zero,hc.two,hc.factor,ho,hw,hl,arenaEnd,
    NLAPolynomialMultipointLayout.workspaceEnd,NLAPolynomialMultipointLayout.globalSize]

theorem trial_ready (k N Q m ps qs nodes B M pOut : ℕ) (s : MachineState)
    (h : Inputs N Q m ps qs nodes B M s) (hc : Constants k s)
    (hp : s.indices 40210=pOut)
    (ho : s.indices 2636=outputBase k m (arenaEnd k N m B))
    (hw : s.indices 2616=compactFront k m (arenaEnd k N m B))
    (hl : s.indices 2605=2^Nat.clog 2 m) :
    (run trialAssignments s).indices 40212=outputBase k m (arenaEnd k N m B) ∧
      (run trialAssignments s).indices 40213=arenaEnd k Q m (arenaEnd k N m B) ∧
      (run trialAssignments s).indices 40214=arenaEnd k Q m (arenaEnd k N m B)+4*m ∧
      (run trialAssignments s).indices 39000=m ∧ (run trialAssignments s).indices 39001=M ∧
      (run trialAssignments s).indices 39002=pOut ∧
      (run trialAssignments s).indices 39003=outputBase k m (arenaEnd k N m B) ∧
      (run trialAssignments s).indices 39004=arenaEnd k Q m (arenaEnd k N m B)+4*m ∧
      (run trialAssignments s).indices 39005=arenaEnd k Q m (arenaEnd k N m B) := by
  simp [trialAssignments,run,applyAssignment,destination,value,h.qCount,h.count,h.trials,
    hc.zero,hc.two,hc.four,hc.factor,hp,ho,hw,hl,arenaEnd,
    NLAPolynomialMultipointLayout.workspaceEnd,NLAPolynomialMultipointLayout.globalSize,Nat.mul_comm]

theorem constants_run (k : ℕ) (s : MachineState) (h : Constants k s) (a : List Assignment)
    (ha : a=qAssignments ∨ a=trialAssignments) : Constants k (run a s) := by
  constructor <;>
    rcases ha with rfl|rfl <;>
    simp [qAssignments,trialAssignments,run,applyAssignment,destination,value,h.zero,h.two,h.four,h.factor]

end NLAPhaseTwinEvaluationMetadata
