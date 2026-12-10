module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterCallsWork

@[expose] public section

/-! The outer budget is computed by an actual ceil-log loop on the ordinary
candidate count. No budget, prepared cache or future execution is an entry
assumption. All initial memory and real registers are preserved exactly. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALargeAnnulusOuterPreparation NLALargeAnnulusOuterProgram NLALargeAnnulusOuterCalls

def budget (n : ℕ) : ℕ := Nat.clog 2 n+1

def Metadata (m B source arena n : ℕ) (s : MachineState) : Prop :=
  s.indices 30000=m ∧ s.indices 30001=source ∧ s.indices 30002=arena ∧
    s.indices 30003=B ∧ s.indices 30004=0 ∧ s.indices 30005=1 ∧
    s.indices 30006=n ∧ s.indices 30015=budget n

theorem metadata_transfer (m B source arena n : ℕ) (s t : MachineState)
    (h : Metadata m B source arena n s)
    (hi : ∀ i,i ∈ [30000,30001,30002,30003,30004,30005,30006,30015] →
      t.indices i=s.indices i) : Metadata m B source arena n t := by
  obtain ⟨hM,hS,hA,hB,hZero,hOne,hN,hBudget⟩:=h
  exact ⟨(hi 30000 (by decide)).trans hM,(hi 30001 (by decide)).trans hS,
    (hi 30002 (by decide)).trans hA,(hi 30003 (by decide)).trans hB,
    (hi 30004 (by decide)).trans hZero,(hi 30005 (by decide)).trans hOne,
    (hi 30006 (by decide)).trans hN,(hi 30015 (by decide)).trans hBudget⟩

theorem initial_prefix (radix : ℕ) (initial : MachineState) (hpc : initial.pc=0) :
    ∃ ready,execute (outerProgram radix) (3*Nat.clog 2 (initial.indices 18)+21) initial=some ready ∧
      ready.pc=address radix 3 ∧
      Metadata (initial.indices 0) (initial.indices 197) (initial.indices 15)
        (initial.indices 17) (initial.indices 18) ready ∧
      ready.indices 30010=initial.indices 18 ∧ ready.indices 30011=initial.indices 19 ∧
      ready.indices 30012=initial.indices 20 ∧ ready.indices 30014=budget (initial.indices 18) ∧
      ready.memory=initial.memory ∧ ready.registers=initial.registers ∧
      (∀ i,30016 ≤ i → ready.indices i=initial.indices i) := by
  let setup:=returned radix 0 (run setupAssignments {initial with pc:=0})
  have hSetup : execute (outerProgram radix) 12 initial=some setup :=
    assignment_call radix 0 setupAssignments (by decide) rfl initial (by simpa [address,blockLengths] using hpc)
  have hSetupPc : setup.pc=address radix 1 :=
    returned_linear radix 0 _ (by decide) (by decide)
  obtain ⟨hZero,hOne,hM,hSource,hArena,hB,hN,hK,hCandidate,hFront,hLogArg⟩:=
    setup_values {initial with pc:=0}
  have hArg : setup.indices 105=initial.indices 18 := hLogArg
  obtain ⟨logResult,hLog,hLogHalt,_,hClog,_,_,_,_,_,_,hLogMem,hLogReal,hLogIndex⟩:=
    NLANaturalCeilLog.ceilLogProgram_correct (initial.indices 18) {setup with pc:=0} rfl hArg
  have hLogCall:=execute_call radix 1 NLANaturalCeilLog.ceilLogProgram (by decide)
    rfl setup logResult hSetupPc (3*Nat.clog 2 (initial.indices 18)+5) hLog hLogHalt
  let mid:=returned radix 1 logResult
  have hMidPc : mid.pc=address radix 2 :=
    returned_linear radix 1 _ (by decide) (by decide)
  have hMidZero : mid.indices 30004=0 :=
    (hLogIndex 30004 (by decide) (by decide) (by decide) (by decide)).trans hZero
  have hMidOne : mid.indices 30005=1 :=
    (hLogIndex 30005 (by decide) (by decide) (by decide) (by decide)).trans hOne
  let ready:=returned radix 2 (run budgetAssignments {mid with pc:=0})
  have hBudgetCall : execute (outerProgram radix) 3 mid=some ready :=
    assignment_call radix 2 budgetAssignments (by decide) rfl mid hMidPc
  have hBudgetValues:=budget_values {mid with pc:=0} hMidZero hMidOne
  have hReadyBudget : ready.indices 30014=budget (initial.indices 18) ∧
      ready.indices 30015=budget (initial.indices 18) := by
    change (run budgetAssignments {mid with pc:=0}).indices 30014=_ ∧
      (run budgetAssignments {mid with pc:=0}).indices 30015=_
    simpa only [budget,show mid.indices 100=Nat.clog 2 (initial.indices 18) from hClog] using hBudgetValues
  have hCarry : ∀ i,30000 ≤ i → i≠30014 → i≠30015 → ready.indices i=setup.indices i := by
    intro i hi h14 h15
    have hBudgetFrame : (run budgetAssignments {mid with pc:=0}).indices i=mid.indices i := by
      apply run_index_outside
      intro a ha
      simp only [budgetAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · simpa only [destination] using h14
      · simpa only [destination] using h15
    exact hBudgetFrame.trans (hLogIndex i (by omega) (by omega) (by omega) (by omega))
  have hMeta : Metadata (initial.indices 0) (initial.indices 197) (initial.indices 15)
      (initial.indices 17) (initial.indices 18) ready :=
    ⟨(hCarry 30000 (by decide) (by decide) (by decide)).trans hM,
      (hCarry 30001 (by decide) (by decide) (by decide)).trans hSource,
      (hCarry 30002 (by decide) (by decide) (by decide)).trans hArena,
      (hCarry 30003 (by decide) (by decide) (by decide)).trans hB,
      (hCarry 30004 (by decide) (by decide) (by decide)).trans hZero,
      (hCarry 30005 (by decide) (by decide) (by decide)).trans hOne,
      (hCarry 30006 (by decide) (by decide) (by decide)).trans hN,hReadyBudget.2⟩
  have hMemory : ready.memory=initial.memory :=
    (run_memory budgetAssignments {mid with pc:=0}).trans
      (hLogMem.trans (run_memory setupAssignments {initial with pc:=0}))
  have hReals : ready.registers=initial.registers :=
    (run_reals budgetAssignments {mid with pc:=0}).trans
      (hLogReal.trans (run_reals setupAssignments {initial with pc:=0}))
  have hAll : execute (outerProgram radix) (3*Nat.clog 2 (initial.indices 18)+21) initial=some ready := by
    rw [show 3*Nat.clog 2 (initial.indices 18)+21=
      12+((3*Nat.clog 2 (initial.indices 18)+5+1)+3) by omega,
      execute_add,hSetup,Option.bind_some,execute_add,hLogCall,Option.bind_some]
    exact hBudgetCall
  refine ⟨ready,hAll,returned_linear radix 2 _ (by decide) (by decide),hMeta,
    (hCarry 30010 (by decide) (by decide) (by decide)).trans hK,
    (hCarry 30011 (by decide) (by decide) (by decide)).trans hCandidate,
    (hCarry 30012 (by decide) (by decide) (by decide)).trans hFront,
    hReadyBudget.1,hMemory,hReals,?_⟩
  intro i hi
  have hSetupFrame : setup.indices i=initial.indices i := by
    apply setup_index_frame
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  exact (hCarry i (by omega) (by omega) (by omega)).trans hSetupFrame

end NLALargeAnnulusOuterInitialization
end
