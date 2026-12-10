module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterInitializationWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterFilterCallsWork

@[expose] public section

/-! Actual geometric-word marshalling and finite outer-counter advance.
All copies, index conversions, saved-pointer restoration and branches are
charged instructions in the already fixed outer controller. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterFilterPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALargeAnnulusOuterPreparation NLALargeAnnulusOuterProgram NLALargeAnnulusOuterCalls

theorem filter_prepare (radix m : ℕ) (Y : ℂ) (R a : ℝ) (initial : MachineState)
    (hpc : initial.pc=address radix 9) (hM : initial.indices 30000=m)
    (hY : (⟨initial.registers 10,initial.registers 11⟩ : ℂ)=Y)
    (hR : initial.registers 12=R) (hA : initial.registers 6001=a)
    (hZero : initial.indices 30004=0) :
    ∃ ready,execute (outerProgram radix) 12 initial=some ready ∧
      ready.pc=address radix 11 ∧ ready.indices 0=initial.indices 30010 ∧
      ready.indices 15=initial.indices 30011 ∧ ready.indices 16=initial.indices 30013 ∧
      (⟨ready.registers 8,ready.registers 9⟩ : ℂ)=Y ∧
      ready.registers 10=((m+3 : ℕ):ℝ)*R+a ∧ ready.memory=initial.memory ∧
      (∀ i,i≠0 → i≠15 → i≠16 → ready.indices i=initial.indices i) ∧
      (∀ i,i≠0 → i≠1 → i≠8 → i≠9 → i≠10 → ready.registers i=initial.registers i) := by
  obtain ⟨args,hArgs,hHalt,_,hCentre,hRadius,hMemory,hIndices,hReals⟩:=
    NLAAnnulusControllerFieldPreparation.filterArgs_correct m Y R a
      {initial with pc:=0} rfl hM hY hR hA
  have hArgsCall:=execute_call radix 9 NLAAnnulusControllerFieldPreparation.filterArgsProgram
    (by decide) rfl initial args hpc 7 hArgs hHalt
  let mid:=returned radix 9 args
  have hMidPc : mid.pc=address radix 10 := returned_linear radix 9 args (by decide) (by decide)
  have hMidZero : mid.indices 30004=0 := (congrFun hIndices 30004).trans hZero
  let ready:=returned radix 10 (run filterAssignments {mid with pc:=0})
  have hPrepare:=assignment_call radix 10 filterAssignments (by decide) rfl mid hMidPc
  obtain ⟨h0,h15,h16⟩:=filter_values {mid with pc:=0} hMidZero
  have hAll : execute (outerProgram radix) 12 initial=some ready := by
    change execute (outerProgram radix) (8+4) initial=some ready
    rw [execute_add,hArgsCall,Option.bind_some]
    exact hPrepare
  have hReadyReals : ready.registers=mid.registers := run_reals _ _
  refine ⟨ready,hAll,returned_linear radix 10 _ (by decide) (by decide),
    h0.trans (congrFun hIndices 30010),h15.trans (congrFun hIndices 30011),
    h16.trans (congrFun hIndices 30013),?_,?_,
    (run_memory filterAssignments {mid with pc:=0}).trans hMemory,?_,?_⟩
  · rw [hReadyReals]
    exact hCentre
  · rw [hReadyReals]
    exact hRadius
  · intro i hNe0 hNe15 hNe16
    have hFrame : (run filterAssignments {mid with pc:=0}).indices i=mid.indices i := by
      apply run_index_outside
      intro x hx
      simp only [filterAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · simpa only [destination] using hNe0
      · simpa only [destination] using hNe15
      · simpa only [destination] using hNe16
    exact hFrame.trans (congrFun hIndices i)
  · intro i hNe0 hNe1 hNe8 hNe9 hNe10
    exact (congrFun hReadyReals i).trans (hReals i hNe0 hNe1 hNe8 hNe9 hNe10)

theorem advance_call (radix remaining : ℕ) (initial : MachineState)
    (hpc : initial.pc=address radix 12) (hRemaining : initial.indices 30014=remaining)
    (hZero : initial.indices 30004=0) (hOne : initial.indices 30005=1) :
    ∃ final,execute (outerProgram radix) 4 initial=some final ∧
      final.pc=(if remaining-1=0 then address radix 13 else address radix 3) ∧
      final.indices 30010=initial.indices 0 ∧ final.indices 30011=initial.indices 15 ∧
      final.indices 30014=remaining-1 ∧ final.memory=initial.memory ∧
      final.registers=initial.registers ∧
      (∀ i,i≠30010 → i≠30011 → i≠30014 → final.indices i=initial.indices i) := by
  let result:=run advanceAssignments {initial with pc:=0}
  have hExec:=assignment_call radix 12 advanceAssignments (by decide) rfl initial hpc
  obtain ⟨hK,hSource,hCount⟩:=advance_values {initial with pc:=0} hZero hOne
  have hFrame : ∀ i,i≠30010 → i≠30011 → i≠30014 → result.indices i=initial.indices i := by
    intro i h10 h11 h14
    change (run advanceAssignments {initial with pc:=0}).indices i=initial.indices i
    apply run_index_outside
    intro x hx
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · simpa only [destination] using h10
    · simpa only [destination] using h11
    · simpa only [destination] using h14
  have hResultZero : result.indices 30004=0 :=
    (hFrame 30004 (by decide) (by decide) (by decide)).trans hZero
  have hResultCount : result.indices 30014=remaining-1 := by
    simpa only [hRemaining] using hCount
  refine ⟨returned radix 12 result,hExec,?_,hK,hSource,hResultCount,
    run_memory _ _,run_reals _ _,hFrame⟩
  simpa only [hResultCount] using returned_advance radix result hResultZero

end NLALargeAnnulusOuterFilterPreparation
end
