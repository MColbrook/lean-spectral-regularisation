module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Attributed ordinary metadata frames and finite SSA equations for the
statistics caller. No norm, vector or execution certificate is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData

theorem Cache.transfer {initial before after : MachineState} {j : ℕ}
    (h : Cache initial j before) (hi : ∀ i,Protected i → after.indices i=before.indices i) :
    Cache initial j after :=
  ⟨(hi _ (by unfold Protected;decide)).trans h.n,
    (hi _ (by unfold Protected;decide)).trans h.old_width,
    (hi _ (by unfold Protected;decide)).trans h.old_frontier,
    (hi _ (by unfold Protected;decide)).trans h.X,
    (hi _ (by unfold Protected;decide)).trans h.Y,
    (hi _ (by unfold Protected;decide)).trans h.transpose,
    (hi _ (by unfold Protected;decide)).trans h.alpha,
    (hi _ (by unfold Protected;decide)).trans h.beta,
    (hi _ (by unfold Protected;decide)).trans h.pairing,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.frontier,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two,
    (hi _ (by unfold Protected;decide)).trans h.bits,
    fun i hLow hHigh=>(hi (113630+(i-18)) (by unfold Protected;omega)).trans (h.metadata i hLow hHigh)⟩

theorem Cache.initial_pc {initial t : MachineState} {j pc : ℕ}
    (h : Cache {initial with pc:=pc} j t) : Cache initial j t := by exact {h with}

theorem Cache.row_inputs {initial t : MachineState} {j : ℕ} (h : Cache initial j t) :
    RowInputs (initial.indices 0) (transposeBase (initial.indices 0) (initial.indices 31))
      (initial.indices 16) (alphaBase (initial.indices 0) (initial.indices 31))
      (betaBase (initial.indices 0) (initial.indices 31))
      (pairingBase (initial.indices 0) (initial.indices 31)) j t :=
  ⟨h.n,h.Y,h.transpose,h.alpha,h.beta,h.pairing,h.counter,h.zero,h.one,h.two⟩

theorem RowInputs.transfer {n Xt Y alpha beta pair j : ℕ} {before after : MachineState}
    (h : RowInputs n Xt Y alpha beta pair j before)
    (hi : ∀ i,Protected i → after.indices i=before.indices i) :
    RowInputs n Xt Y alpha beta pair j after :=
  ⟨(hi _ (by unfold Protected;decide)).trans h.n,
    (hi _ (by unfold Protected;decide)).trans h.Y,
    (hi _ (by unfold Protected;decide)).trans h.transpose,
    (hi _ (by unfold Protected;decide)).trans h.alpha,
    (hi _ (by unfold Protected;decide)).trans h.beta,
    (hi _ (by unfold Protected;decide)).trans h.pairing,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two⟩

theorem RowInputs.pc {n Xt Y alpha beta pair j : ℕ} {t : MachineState}
    (h : RowInputs n Xt Y alpha beta pair j t) (pc : ℕ) :
    RowInputs n Xt Y alpha beta pair j {t with pc:=pc} := by exact {h with}

theorem assignment_protected (args : List Assignment)
    (ha : args=alphaAssignments ∨ args=betaAssignments ∨ args=pairAssignments)
    (t : MachineState) (i : ℕ) (hi : Protected i) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl|rfl <;>
    simp [alphaAssignments,betaAssignments,pairAssignments,destination] <;>
    unfold Protected at hi <;> omega

theorem assignment_indices (args : List Assignment)
    (ha : args=alphaAssignments ∨ args=betaAssignments ∨ args=pairAssignments)
    (t : MachineState) (i : ℕ) (hi : 47200 ≤ i)
    (hs : i<59000 ∨ 59106 ≤ i) (hp : i<113600 ∨ 113700 ≤ i) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl|rfl <;>
    simp [alphaAssignments,betaAssignments,pairAssignments,destination] <;> omega

theorem initial_safe : NLANaturalIndexSSA.Safe initialAssignments := by decide

theorem initial_low (t : MachineState) (i : ℕ) (hi : i<3200) :
    (run initialAssignments t).indices i=t.indices i := by
  apply run_index_outside
  have h : ∀ a∈initialAssignments,3200 ≤ destination a := by decide
  intro a ha he
  have ha:=h a ha
  omega

theorem initial_equations (t : MachineState) :
    ∀ a∈initialAssignments,(run initialAssignments t).indices (destination a)=
      NLANaturalIndexCode.value a (run initialAssignments t).indices :=
  NLANaturalIndexSSA.run_equations initialAssignments initial_safe t

theorem initial_zero (t : MachineState) : (run initialAssignments t).indices 113690=0 :=
  initial_equations t (.literal 113690 0) (by simp [initialAssignments])

theorem initial_copy (t : MachineState) (d source : ℕ)
    (ha : Assignment.add d source 113690∈initialAssignments) (hs : source<3200) :
    (run initialAssignments t).indices d=t.indices source := by
  have h:=initial_equations t (.add d source 113690) ha
  change (run initialAssignments t).indices d=
    (run initialAssignments t).indices source+(run initialAssignments t).indices 113690 at h
  rwa [initial_low t source hs,initial_zero,Nat.add_zero] at h

theorem Cache.advance {initial t : MachineState} {j : ℕ} (h : Cache initial j t) :
    Cache initial (j+1) (prepared 4 2 advanceAssignments t) := by
  constructor <;> try (solve | simp [prepared,callResult,run,advanceAssignments,applyAssignment,
    destination,NLANaturalIndexCode.value,h.n,h.old_width,h.old_frontier,h.X,h.Y,
    h.transpose,h.alpha,h.beta,h.pairing,h.counter,h.frontier,h.zero,h.one,h.two,h.bits])
  intro i hLow hHigh
  have hFrame : (prepared 4 2 advanceAssignments t).indices (113630+(i-18))=
      t.indices (113630+(i-18)) := by
    change (run advanceAssignments {t with pc:=0}).indices (113630+(i-18))=t.indices (113630+(i-18))
    apply run_index_outside
    simp [advanceAssignments,destination]
    omega
  exact hFrame.trans (h.metadata i hLow hHigh)

theorem return_values {initial t : MachineState} {j : ℕ} (h : Cache initial j t) :
    (prepared 5 6 returnAssignments t).indices 0=initial.indices 0 ∧
    (prepared 5 6 returnAssignments t).indices 1=initial.indices 1 ∧
    (prepared 5 6 returnAssignments t).indices 15=alphaBase (initial.indices 0) (initial.indices 31) ∧
    (prepared 5 6 returnAssignments t).indices 16=betaBase (initial.indices 0) (initial.indices 31) ∧
    (prepared 5 6 returnAssignments t).indices 17=pairingBase (initial.indices 0) (initial.indices 31) ∧
    (prepared 5 6 returnAssignments t).indices 31=finalEnd (initial.indices 0) (initial.indices 31) := by
  simp [prepared,callResult,run,returnAssignments,applyAssignment,destination,
    NLANaturalIndexCode.value,h.n,h.old_width,h.alpha,h.beta,h.pairing,h.frontier,h.zero]

theorem return_safe : NLANaturalIndexSSA.Safe returnAssignments := by decide

theorem return_equations (t : MachineState) : ∀ a∈returnAssignments,
    (run returnAssignments t).indices (destination a)=
      NLANaturalIndexCode.value a (run returnAssignments t).indices :=
  NLANaturalIndexSSA.run_equations returnAssignments return_safe t

theorem return_high (t : MachineState) (i : ℕ) (hi : 113600 ≤ i) :
    (run returnAssignments t).indices i=t.indices i := by
  apply run_index_outside
  have h : ∀ a∈returnAssignments,destination a<113600 := by decide
  intro a ha he
  have h:=h a ha
  omega

theorem return_bits {initial t : MachineState} {j : ℕ} (h : Cache initial j t) :
    (prepared 5 6 returnAssignments t).indices 4500=initial.indices 4500 := by
  have he:=return_equations {t with pc:=0} (.add 4500 113648 113690) (by simp [returnAssignments])
  change (prepared 5 6 returnAssignments t).indices 4500=
    (run returnAssignments {t with pc:=0}).indices 113648+
      (run returnAssignments {t with pc:=0}).indices 113690 at he
  rwa [return_high _ _ (by decide),return_high _ _ (by decide),h.bits,h.zero,Nat.add_zero] at he

theorem return_metadata {initial t : MachineState} {j : ℕ} (h : Cache initial j t)
    (i : ℕ) (hLow : 18 ≤ i) (hHigh : i ≤ 35) (hNot : i≠31) :
    (prepared 5 6 returnAssignments t).indices i=initial.indices i := by
  have hMem : Assignment.add i (113630+(i-18)) 113690∈returnAssignments := by
    interval_cases i <;> simp_all [returnAssignments]
  have he:=return_equations {t with pc:=0} (.add i (113630+(i-18)) 113690) hMem
  change (prepared 5 6 returnAssignments t).indices i=
    (run returnAssignments {t with pc:=0}).indices (113630+(i-18))+
      (run returnAssignments {t with pc:=0}).indices 113690 at he
  rw [return_high _ _ (by omega),return_high _ _ (by decide),h.zero,Nat.add_zero] at he
  exact he.trans (h.metadata i hLow hHigh)

end NLALocalIterationCandidateStatisticsCache
end
