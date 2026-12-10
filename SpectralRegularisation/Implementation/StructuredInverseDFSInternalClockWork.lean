module

public import SpectralRegularisation.Implementation.StructuredInverseDFSClockWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSResumeWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSParentCertificateWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSInternalClock
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode NLAStructuredInverseDFSNodeFrames
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSControlStructure NLAStructuredInverseDFSBasicCalls
  NLAStructuredInverseDFSFirstDescent NLAStructuredInverseDFSFirstChildValue NLAStructuredInverseDFSSecondCall
  NLAStructuredInverseDFSSubtreeModel NLAStructuredInverseDFSResume NLAStructuredInverseDFSAssemblyFrames
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients NLAStructuredInverseDFSRetained
  NLAStructuredInverseDFSParentCertificate NLAStructuredInverseDFSSecondParent
open scoped ComplexOrder

/-- The two recursively completed children are applied only to input arrays
actually copied by this same fixed controller. The final level induction below
discharges this induction hypothesis, rather than supplying child traces. -/
theorem internal_execute_clock {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w level budget : ℕ) (hn : 1 ≤ n)
    (ih : ∀ (base cursor depth : ℕ) (s : MachineState), s.pc=address scheme 0 →
      EntryInputs n w base cursor depth s → NodeInput n w base s.memory → cursor+3*level ≤ base →
      ∃ ticks final, execute (controller scheme) ticks s=some final ∧
        SubtreeResult scheme n w base cursor depth level s final ∧ ticks ≤ budget)
    (base cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 2)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3*(level+1) ≤ base) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme (n+n) w base cursor depth (level+1) s final ∧
      ticks ≤ 2*budget+NLAStructuredInverseDFSClock.bodyClock q R n w base := by
  let b := NLAStructuredInverseDFSLayout.childBase (n+n) n w base
  let M := NLAMatrixMemoryRefinement.readBlock s.memory base (n+n) n 0 0
  let A := readRect s.memory base (n+n) (n+n)
  have hBaseInput : base ≤ inputEnd (n+n) w base := by dsimp only [inputEnd,inputNodes,inputV,inputU];omega
  have hBaseChild : base ≤ b := hBaseInput.trans (inputEnd_le_child (n+n) n w base)
  have hOwnStack : cursor+3 ≤ base := by omega
  have hChildStack : cursor+3+3*level ≤ base := by omega
  obtain ⟨tFirst,rawFirst,hFirstTrace,htFirst,hEntryFirst,hInputFirst,hAFirst,hGFirst,hWordsFirst,hmFirst,hiFirst,hrFirst⟩ :=
    first_descent_value_trace n w base cursor depth s h hInput hOwnStack
  let first : MachineState := {rawFirst with pc:=address scheme 0}
  have heFirst : execute (controller scheme) tFirst s=some first :=
    controller_chain_execute scheme 2 (address scheme 0) firstDescentSources (by decide)
      (by simp [firstDescentSources,NLAStructuredInverseDFSHalf.halfSources]) rfl s rawFirst tFirst hpc hFirstTrace
  have hFirstEntry : EntryInputs n w b (cursor+3) (depth+1) first :=
    EntryInputs.transfer_core n w b (cursor+3) (depth+1) hEntryFirst (by intros;rfl)
  obtain ⟨tChild1,child1,heChild1,hChild1,htChild1⟩ := ih b (cursor+3) (depth+1) first rfl hFirstEntry hInputFirst
    (hChildStack.trans hBaseChild)
  obtain ⟨tResume1,ready1,heResume1,hpcReady1,htResume1,hControls1,hCache1,hmResume1,hiResume1,hrResume1⟩ :=
    resume_after_child scheme (n+n) n w base 1 cursor depth level first child1 hChild1 hOwnStack hWordsFirst
  have hpc1 : ready1.pc=address scheme 6 := by simpa using hpcReady1
  have hPrefix1 (x : ℕ) (hlo : base ≤ x) (hhi : x < b) : ready1.memory x=first.memory x := by
    rw [hmResume1]
    exact SubtreeResult.low_frame scheme n w b (cursor+3) (depth+1) level first child1 hChild1 x hhi (Or.inr (by omega))
  have hInputLow1 (x : ℕ) (hlo : base ≤ x) (hhi : x < inputEnd (n+n) w base) :
      ready1.memory x=s.memory x := by
    apply (hPrefix1 x hlo (hhi.trans_le (inputEnd_le_child (n+n) n w base))).trans
    exact hmFirst x (Or.inl hhi) (Or.inr (by omega))
  have hGathered1 : Gathered n w base s.memory ready1.memory :=
    Gathered.interval_transfer n w base s.memory first.memory ready1.memory hGFirst
      (by intro x hlo hhi;exact hPrefix1 x hlo (hhi.trans_le
        (NLAStructuredInverseDFSFirstPrefix.firstBase_le_child (n+n) n w base)))
  have hParent1 := parent_certificate_of_gathered n w base s.memory ready1.memory hInput hGathered1 hInputLow1
  have hLeft1 : readRect ready1.memory b n n*M=1 := by
    rw [hmResume1]
    have hLeft := hChild1.left_inverse
    change readRect child1.memory b n n*readRect first.memory b n n=1 at hLeft
    rw [hAFirst] at hLeft
    exact hLeft
  have hRight1 : M*readRect ready1.memory b n n=1 := by
    rw [hmResume1]
    have hRight := hChild1.right_inverse
    change readRect first.memory b n n*readRect child1.memory b n n=1 at hRight
    rw [hAFirst] at hRight
    exact hRight
  obtain ⟨tSecond,second,heSecond,hpcSecond,htSecond,hEntrySecond,hInputSecond,hASecond,hRetained,hRawSecond,hKSecond,hWordsSecond,hmSecond,hiSecond,hrSecond⟩ :=
    second_descent_execute scheme hq (n+n) n w base cursor depth rfl ready1 hpc1 hControls1 hCache1
      M hLeft1 hRight1 hParent1.displacement hParent1.positive hParent1.apart hParent1.right_injective hOwnStack
  obtain ⟨tChild2,child2,heChild2,hChild2,htChild2⟩ := ih b (cursor+3) (depth+1) second hpcSecond hEntrySecond hInputSecond
    (hChildStack.trans hBaseChild)
  obtain ⟨tResume2,ready2,heResume2,hpcReady2,htResume2,hControls2,hCache2,hmResume2,hiResume2,hrResume2⟩ :=
    resume_after_child scheme (n+n) n w base 2 cursor depth level second child2 hChild2 hOwnStack hWordsSecond
  have hpc2 : ready2.pc=address scheme 7 := by simpa using hpcReady2
  have hPrefix2 (x : ℕ) (hlo : base ≤ x) (hhi : x < b) : ready2.memory x=second.memory x := by
    rw [hmResume2]
    exact SubtreeResult.low_frame scheme n w b (cursor+3) (depth+1) level second child2 hChild2 x hhi (Or.inr (by omega))
  have hRetFrame : RetainedFrame (firstData (n+n) n w base) second.memory ready2.memory :=
    RetainedFrame.from_interval _ second.memory ready2.memory base (secondInverse (n+n) n w base)
      (first_retained_bounds (n+n) n w base rfl)
      (by intro x hlo hhi;exact hPrefix2 x hlo (hhi.trans_le (secondInverse_le_child (n+n) n w base)))
  have hRawReturn : RawFrame (firstData (n+n) n w base) second.memory ready2.memory :=
    RawFrame.from_interval _ second.memory ready2.memory base (firstBase (n+n) n w base)
      (first_raw_bounds (n+n) n w base rfl)
      (by intro x hlo hhi;exact hPrefix2 x hlo (hhi.trans_le
        (NLAStructuredInverseDFSFirstPrefix.firstBase_le_child (n+n) n w base)))
  have hParentSecond := ParentCertificate.transfer n w base M A ready1.memory second.memory hParent1 hRawSecond
  have hParent2 := ParentCertificate.transfer n w base M A second.memory ready2.memory hParentSecond hRawReturn
  have hRetained2 := Retained.transfer (firstData (n+n) n w base) second.memory ready2.memory hRetained hRetFrame
  have hRead (address rows cols : ℕ)
      (hs : (address,2*rows*cols) ∈ retainedSpans (firstData (n+n) n w base)) :
      readRect ready2.memory address rows cols=readRect second.memory address rows cols :=
    readRect_interval_frame second.memory ready2.memory address address rows cols (address+2*rows*cols)
      le_rfl le_rfl (hRetFrame (address,2*rows*cols) hs)
  have hK := hRead (principal (n+n) n w base) n n (by simp [retainedSpans,inputSpans,firstData])
  have hS := hRead (NLAStructuredInverseSchurProgram.schurBase (firstData (n+n) n w base)) n n
    (by simp [retainedSpans,firstData])
  have hKM : readRect ready2.memory (principal (n+n) n w base) n n*M=1 := by rw [hK,hKSecond];exact hLeft1
  have hMK : M*readRect ready2.memory (principal (n+n) n w base) n n=1 := by rw [hK,hKSecond];exact hRight1
  have hChildLeft2 : readRect ready2.memory b n n*
      readRect ready2.memory (NLAStructuredInverseSchurProgram.schurBase (firstData (n+n) n w base)) n n=1 := by
    rw [hS,hmResume2]
    have hLeft := hChild2.left_inverse
    change readRect child2.memory b n n*readRect second.memory b n n=1 at hLeft
    rw [hASecond] at hLeft
    exact hLeft
  have hChildRight2 : readRect ready2.memory (NLAStructuredInverseSchurProgram.schurBase (firstData (n+n) n w base)) n n*
      readRect ready2.memory b n n=1 := by
    rw [hS,hmResume2]
    have hRight := hChild2.right_inverse
    change readRect second.memory b n n*readRect child2.memory b n n=1 at hRight
    rw [hASecond] at hRight
    exact hRight
  obtain ⟨tAfter,rawFinal,hAfterTrace,htAfter,hLeft,hRight,hEntryFinal,hmAfter,hiAfter,hrAfter⟩ :=
    second_parent_trace scheme hq (n+n) n w base cursor depth rfl hn ready2 hControls2 hCache2 hRetained2
      M hKM hMK hParent2.displacement hChildLeft2 hChildRight2 hParent2.apart hParent2.left_injective A hParent2.split
  let final : MachineState := {rawFinal with pc:=address scheme 3}
  have heAfter : execute (controller scheme) tAfter ready2=some final :=
    controller_chain_execute scheme 7 (address scheme 3) (secondAfterSources scheme) (by decide)
      (by simp [secondAfterSources,NLAStructuredInverseDFSResultCopy.sources]) rfl ready2 rawFinal tAfter hpc2 hAfterTrace
  have heAll : execute (controller scheme)
      (tFirst+tChild1+tResume1+tSecond+tChild2+tResume2+tAfter) s=some final := by
    simp only [execute_add,heFirst,Option.bind_some,heChild1,heResume1,heSecond,heChild2,heResume2,heAfter]
  refine ⟨_,final,heAll,subtree_result_of_low_frame scheme (n+n) w base cursor depth (level+1) _ s final
    heAll rfl hLeft hRight ?_ ?_ ?_ ?_,?_⟩
  · exact EntryInputs.transfer_core (n+n) w base cursor depth hEntryFinal (by intros;rfl)
  · intro x hx hOutside
    have hOutsideOwn : x < cursor ∨ cursor+3 ≤ x := by omega
    have hOutsideChild : x < cursor+3 ∨ cursor+3+3*level ≤ x := by omega
    have hmChild1 := SubtreeResult.low_frame scheme n w b (cursor+3) (depth+1) level first child1 hChild1
      x (hx.trans_le hBaseChild) hOutsideChild
    have hmChild2 := SubtreeResult.low_frame scheme n w b (cursor+3) (depth+1) level second child2 hChild2
      x (hx.trans_le hBaseChild) hOutsideChild
    exact (hmAfter x (Or.inl hx)).trans ((congrFun hmResume2 x).trans (hmChild2.trans
      ((hmSecond x (Or.inl (hx.trans_le hBaseInput)) hOutsideOwn).trans ((congrFun hmResume1 x).trans
        (hmChild1.trans (hmFirst x (Or.inl (hx.trans_le hBaseInput)) hOutsideOwn))))))
  · intro i hi
    exact (hiAfter i hi).trans ((hiResume2 i hi).trans ((hChild2.indices i hi).trans
      ((hiSecond i hi).trans ((hiResume1 i hi).trans ((hChild1.indices i hi).trans (hiFirst i hi))))))
  · intro i hi
    exact (hrAfter i hi).trans ((hrResume2 i hi).trans ((hChild2.registers i hi).trans
      ((hrSecond i hi).trans ((hrResume1 i hi).trans ((hChild1.registers i hi).trans (hrFirst i (by omega)))))))
  · dsimp only [NLAStructuredInverseDFSClock.bodyClock]
    omega

end NLAStructuredInverseDFSInternalClock

