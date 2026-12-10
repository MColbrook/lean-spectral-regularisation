module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterMedianPrefixWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterCallsWork

@[expose] public section

/-! Executed prefix of one outer iteration: restore actual candidate words,
reserve fresh four-array scratch, compute their median, and marshal that
computed centre and the cached polynomial arguments for the annulus call. -/
/-! Attribution: the frozen LargeAnnulusOuterMedianPrefixWork proof is reused below.
Only the stated upper-memory frame is strengthened; unchanged proof material
receives zero repeated credit. Original source SHA256 5f6155efdc37e106ff8598d708f8c9c5f08c2cf411a03ea9d24c7838f2863c33. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterMedianPrefixUpper
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALargeAnnulusOuterPreparation NLALargeAnnulusOuterProgram NLALargeAnnulusOuterCalls
  NLAComplexProjectionMemory

theorem median_prefix (radix source F : ℕ) (xs : List ℂ) (hPos : 0 < xs.length)
    (initial : MachineState) (hpc : initial.pc=address radix 3)
    (hCount : initial.indices 30010=xs.length) (hSource : initial.indices 30011=source)
    (hFront : initial.indices 30012=F) (hZero : initial.indices 30004=0)
    (hRead : ReadsComplex initial.memory source xs) (hFresh : source+2*xs.length ≤ F) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=address radix 8 ∧
      ticks ≤ 2*(Nat.clog 2 xs.length*(36*xs.length+7))+12*xs.length+70 ∧
      final.indices 0=initial.indices 30000 ∧ final.indices 15=initial.indices 30001 ∧
      final.indices 17=initial.indices 30002 ∧ final.indices 197=initial.indices 30003 ∧
      final.indices 30012=F+4*xs.length ∧ final.indices 30013=F ∧
      (⟨final.registers 0,final.registers 1⟩ : ℂ)=NLACoordinateMedian.centre xs ∧
      ReadsComplex final.memory source xs ∧
      (∀ x,x < F ∨ F+4*xs.length ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,5111 ≤ i → i≠30012 → i≠30013 → i≠30021 → i≠30022 →
        final.indices i=initial.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=initial.registers i) := by
  let candidates:=returned radix 3 (run candidateAssignments {initial with pc:=0})
  have hCandidates : execute (outerProgram radix) 3 initial=some candidates :=
    assignment_call radix 3 candidateAssignments (by decide) rfl initial hpc
  have hCandidatesPc : candidates.pc=address radix 4 :=
    returned_linear radix 3 _ (by decide) (by decide)
  have hCandidatesMem : candidates.memory=initial.memory := run_memory _ _
  have hCandidatesReals : candidates.registers=initial.registers := run_reals _ _
  have hCandidatesHigh : ∀ i,5111 ≤ i → candidates.indices i=initial.indices i := by
    intro i hi
    change (run candidateAssignments {initial with pc:=0}).indices i=initial.indices i
    apply run_index_outside
    intro a ha
    have hLow : ∀ a ∈ candidateAssignments,destination a < 5111 := by
      simp [candidateAssignments,destination]
    have h:=hLow a ha
    omega
  obtain ⟨hCandidate0,hCandidate15⟩:=candidate_values {initial with pc:=0} hZero
  have hCandidateN : candidates.indices 0=xs.length := hCandidate0.trans hCount
  have hCandidateS : candidates.indices 15=source := hCandidate15.trans hSource
  have hCandidateF : candidates.indices 30012=F :=
    (hCandidatesHigh 30012 (by decide)).trans hFront
  obtain ⟨arena,hArenaExec,hArenaPc,hArena0,hArena15,hArena16,hArenaFront,
    hArenaMem,hArenaReals,hArenaIndex⟩:=arena_call radix xs.length F candidates
      hCandidatesPc hCandidateN hCandidateF
  have hArenaZero : arena.indices 30004=0 :=
    (hArenaIndex 30004 (by decide) (by decide) (by decide) (by decide)).trans
      ((hCandidatesHigh 30004 (by decide)).trans hZero)
  let saved:=returned radix 5 (run saveArenaAssignments {arena with pc:=0})
  have hSave : execute (outerProgram radix) 2 arena=some saved :=
    assignment_call radix 5 saveArenaAssignments (by decide) rfl arena hArenaPc
  have hSavedPc : saved.pc=address radix 6 :=
    returned_linear radix 5 _ (by decide) (by decide)
  have hSavedMem : saved.memory=arena.memory := run_memory _ _
  have hSavedReals : saved.registers=arena.registers := run_reals _ _
  have hSavedIndex : ∀ i,i≠30013 → saved.indices i=arena.indices i := by
    intro i hi
    change (run saveArenaAssignments {arena with pc:=0}).indices i=arena.indices i
    apply run_index_outside
    intro a ha
    simp only [saveArenaAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    subst a
    simpa only [destination] using hi
  have hSavedN : saved.indices 0=xs.length := (hSavedIndex 0 (by decide)).trans hArena0
  have hSavedS : saved.indices 15=source :=
    (hSavedIndex 15 (by decide)).trans (hArena15.trans hCandidateS)
  have hSavedA : saved.indices 16=F := (hSavedIndex 16 (by decide)).trans hArena16
  have hSavedRead : ReadsComplex saved.memory source xs := by
    rw [hSavedMem,hArenaMem,hCandidatesMem]
    exact hRead
  obtain ⟨medianTicks,median,hMedianExec,hMedianPc,_,_,_,hMedianCentre,hMedianRead,
    hMedianMem,hMedianIndex,hMedianReals,hMedianClock⟩:=
    median_call radix source F xs hPos saved hSavedPc hSavedN hSavedS hSavedA hSavedRead hFresh
  have hMedianZero : median.indices 30004=0 :=
    (hMedianIndex 30004 (by decide)).trans ((hSavedIndex 30004 (by decide)).trans hArenaZero)
  obtain ⟨args,hArgsExec,hArgsHalt,_,h0,h15,h17,h197,hCentre,hArgsMem,hArgsIndex,hArgsReals⟩:=
    queryArgs_correct {median with pc:=0} rfl hMedianZero
  have hArgsCall:=execute_call radix 7 queryArgsProgram (by decide) rfl median args
    hMedianPc 6 hArgsExec hArgsHalt
  let final:=returned radix 7 args
  have hHigh : ∀ i,5111 ≤ i → i≠30012 → i≠30013 → i≠30021 → i≠30022 →
      final.indices i=initial.indices i := by
    intro i hi h12 h13 h21 h22
    exact (hArgsIndex i (by omega) (by omega) (by omega) (by omega)).trans
      ((hMedianIndex i hi).trans ((hSavedIndex i h13).trans
        ((hArenaIndex i (by omega) h12 h21 h22).trans (hCandidatesHigh i hi))))
  have hArgCache : ∀ i,5111 ≤ i → args.indices i=median.indices i := by
    intro i hi
    exact hArgsIndex i (by omega) (by omega) (by omega) (by omega)
  have hFrontFinal : final.indices 30012=F+4*xs.length :=
    (hArgCache 30012 (by decide)).trans ((hMedianIndex 30012 (by decide)).trans
      ((hSavedIndex 30012 (by decide)).trans hArenaFront))
  have hSavedArena : saved.indices 30013=F :=
    (saveArena_value {arena with pc:=0} hArenaZero).trans hArena16
  have hArenaFinal : final.indices 30013=F :=
    (hArgCache 30013 (by decide)).trans ((hMedianIndex 30013 (by decide)).trans hSavedArena)
  have hAll : execute (outerProgram radix) (3+6+2+medianTicks+7) initial=some final := by
    rw [show 3+6+2+medianTicks+7=3+(6+(2+(medianTicks+7))) by omega,
      execute_add,hCandidates,Option.bind_some,execute_add,hArenaExec,Option.bind_some,
      execute_add,hSave,Option.bind_some,execute_add,hMedianExec,Option.bind_some]
    exact hArgsCall
  refine ⟨3+6+2+medianTicks+7,final,hAll,
    returned_linear radix 7 args (by decide) (by decide),(by omega),?_,?_,?_,?_,
    hFrontFinal,hArenaFinal,hCentre.trans hMedianCentre,?_,?_,hHigh,?_⟩
  · exact h0.trans ((hArgCache 30000 (by decide)).symm.trans
      (hHigh 30000 (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact h15.trans ((hArgCache 30001 (by decide)).symm.trans
      (hHigh 30001 (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact h17.trans ((hArgCache 30002 (by decide)).symm.trans
      (hHigh 30002 (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact h197.trans ((hArgCache 30003 (by decide)).symm.trans
      (hHigh 30003 (by decide) (by decide) (by decide) (by decide) (by decide)))
  · change ReadsComplex args.memory source xs
    rw [hArgsMem]
    exact hMedianRead
  · intro x hx
    exact (congrFun hArgsMem x).trans ((hMedianMem x hx).trans
      ((congrFun hSavedMem x).trans ((congrFun hArenaMem x).trans (congrFun hCandidatesMem x))))
  · intro i hi
    exact (hArgsReals i (by omega) (by omega)).trans ((hMedianReals i hi).trans
      ((congrFun hSavedReals i).trans ((congrFun hArenaReals i).trans (congrFun hCandidatesReals i))))

end NLALargeAnnulusOuterMedianPrefixUpper
end
