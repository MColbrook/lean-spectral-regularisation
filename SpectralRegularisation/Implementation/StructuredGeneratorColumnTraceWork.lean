module

public import SpectralRegularisation.Implementation.StructuredGeneratorColumnSetupWork
public import SpectralRegularisation.Implementation.StructuredGeneratorColumnBoundsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorColumnTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredGeneratorColumnProgram NLAStructuredGeneratorColumnSetup
  NLAStructuredGeneratorColumnBounds NLARectangularCropRoot
open scoped ComplexConjugate

/-- The column-padded right generator is constructed by two actual ordinary
conjugate transposes around the charged contiguous row-padding program.
Neither a padded generator nor any successful subroutine trace is supplied. -/
theorem column_trace (n N w source output : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Inputs n N w source output s) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ clock n N w ∧
      readRect final.memory output w N=
        NLAStructuredInversePaddingDisplacement.paddedV n N w hN (readRect s.memory source w n) ∧
      (∀ x, x<output ∨ finish n N w source output ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6600 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let setup := run setupArguments {s with pc:=0}
  obtain ⟨heSetup,hhSetup,hpSetup⟩ := program_correct setupArguments {s with pc:=0} rfl
  have hSetup := setup_values n N w source output s h
  let firstReady := run firstArguments {setup with pc:=0}
  obtain ⟨heFirstArgs,hhFirstArgs,hpFirstArgs⟩ := program_correct firstArguments {setup with pc:=0} rfl
  obtain ⟨hFirst,hFirstCaches⟩ := first_values n N w source output setup hSetup
  obtain ⟨tFirst,first,heFirst,hhFirst,hpFirst,htFirst,hvFirst,hFirstInputs,hmFirst,hiFirst,hrFirst⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct w n source (transposeCopy n N w source output)
      {firstReady with pc:=0} rfl ⟨hFirst.rows_eq,hFirst.cols_eq,hFirst.source_eq,hFirst.output_eq⟩
  have hFirstRetained : Caches n N w source output first :=
    Caches.transfer n N w source output hFirstCaches (by intro i hi;exact hiFirst i (by omega))
  let rowReady := run rowArguments {first with pc:=0}
  obtain ⟨heRowArgs,hhRowArgs,hpRowArgs⟩ := program_correct rowArguments {first with pc:=0} rfl
  obtain ⟨hRow,hRowCaches⟩ := row_values n N w source output first hFirstRetained
  obtain ⟨hSource,hOutput,hCopy,hPad,hFreshFirst,hFreshLast,hStart,hFinish⟩ :=
    layout_bounds n N w source output hN
  obtain ⟨tRow,padded,heRow,hhRow,hpRow,htRow,hvRow,hmRow,hiRow,hrRow⟩ :=
    NLAStructuredGeneratorRowPadding.rowPadding_correct n N w
      (transposeCopy n N w source output) (paddedCopy n N w source output) hN
      {rowReady with pc:=0} rfl ⟨hRow.old_count,hRow.new_count,hRow.source_eq,hRow.output_eq⟩ hCopy
  have hPaddedRetained : Caches n N w source output padded :=
    Caches.transfer n N w source output hRowCaches (by intro i hi;exact hiRow i (by omega))
  let lastReady := run lastArguments {padded with pc:=0}
  obtain ⟨heLastArgs,hhLastArgs,hpLastArgs⟩ := program_correct lastArguments {padded with pc:=0} rfl
  obtain ⟨hLast,hLastCaches⟩ := last_values n N w source output padded hPaddedRetained
  obtain ⟨tLast,final,heLast,hhLast,hpLast,htLast,hvLast,hLastInputs,hmLast,hiLast,hrLast⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct N w (paddedCopy n N w source output) output
      {lastReady with pc:=0} rfl ⟨hLast.rows_eq,hLast.cols_eq,hLast.source_eq,hLast.output_eq⟩
  have hLastTrace := ChainExecution.cons NLARectangularConjugateTranspose.transposeProgram []
    lastReady final final tLast 0 heLast hhLast (ChainExecution.nil final)
  have hLastArgs := ChainExecution.cons (program lastArguments) _ padded lastReady final 4 _
    heLastArgs hhLastArgs hLastTrace
  have hRowTrace := ChainExecution.cons NLAStructuredWordPaddingProgram.padProgram _ rowReady padded final tRow _
    heRow hhRow hLastArgs
  have hRowArgs := ChainExecution.cons (program rowArguments) _ first rowReady final 4 _
    heRowArgs hhRowArgs hRowTrace
  have hFirstTrace := ChainExecution.cons NLARectangularConjugateTranspose.transposeProgram _ firstReady first final tFirst _
    heFirst hhFirst hRowArgs
  have hFirstArgs := ChainExecution.cons (program firstArguments) _ setup firstReady final 4 _
    heFirstArgs hhFirstArgs hFirstTrace
  have hAll := ChainExecution.cons (program setupArguments) _ s setup final 22 _
    heSetup hhSetup hFirstArgs
  have hmSetup : setup.memory=s.memory := run_memory setupArguments _
  have hmFirstArgs : firstReady.memory=setup.memory := run_memory firstArguments _
  have hmRowArgs : rowReady.memory=first.memory := run_memory rowArguments _
  have hmLastArgs : lastReady.memory=padded.memory := run_memory lastArguments _
  refine ⟨tFirst+tRow+tLast+41,final,?_,?_,?_,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · dsimp [clock]
    have hOrder : 80*(w+n+1)^2=80*(n+w+1)^2 := by rw [Nat.add_comm w n]
    rw [hOrder] at htFirst
    omega
  · change readRect final.memory output w N=_ at hvLast ⊢
    change readRect padded.memory (paddedCopy n N w source output) N w=_ at hvRow
    change readRect first.memory (transposeCopy n N w source output) n w=_ at hvFirst
    simpa only [hmLastArgs,hmRowArgs,hmFirstArgs,hmSetup,hvRow,hvFirst,
      NLAStructuredInverseGeneratorPadding.paddedU_conjTranspose] using hvLast
  · intro x hx
    have hOutLast : x<output ∨ output+2*N*w ≤ x := by omega
    have hScratchLast : x<NLARectangularConjugateTranspose.freshBase N w (paddedCopy n N w source output) output ∨
        NLARectangularConjugateTranspose.workspaceEnd N w (paddedCopy n N w source output) output ≤ x := by
      change x<_ ∨ finish n N w source output ≤ x
      omega
    have hOutRow : x<paddedCopy n N w source output ∨ paddedCopy n N w source output+2*N*w ≤ x := by omega
    have hOutFirst : x<transposeCopy n N w source output ∨ transposeCopy n N w source output+2*w*n ≤ x := by
      have hProduct : 2*w*n=2*n*w := by ring
      rw [hProduct]
      omega
    have hScratchFirst : x<NLARectangularConjugateTranspose.freshBase w n source (transposeCopy n N w source output) ∨
        NLARectangularConjugateTranspose.workspaceEnd w n source (transposeCopy n N w source output) ≤ x := by
      change x<_ ∨ paddedCopy n N w source output ≤ x
      omega
    exact (hmLast x hOutLast hScratchLast).trans ((congrFun hmLastArgs x).trans
      ((hmRow x hOutRow).trans ((congrFun hmRowArgs x).trans
      ((hmFirst x hOutFirst hScratchFirst).trans ((congrFun hmFirstArgs x).trans (congrFun hmSetup x))))))
  · intro i hi
    calc final.indices i = lastReady.indices i := hiLast i (by omega)
         _ = padded.indices i := argument_frame lastArguments (by decide) padded i (by omega)
         _ = rowReady.indices i := hiRow i (by omega)
         _ = first.indices i := argument_frame rowArguments (by decide) first i (by omega)
         _ = firstReady.indices i := hiFirst i (by omega)
         _ = setup.indices i := argument_frame firstArguments (by decide) setup i (by omega)
         _ = s.indices i := setup_high_frame s i hi
  · intro i hi
    calc final.registers i = lastReady.registers i := hrLast i hi
         _ = padded.registers i := congrFun (run_reals lastArguments _) i
         _ = rowReady.registers i := hrRow i hi
         _ = first.registers i := congrFun (run_reals rowArguments _) i
         _ = firstReady.registers i := hrFirst i hi
         _ = setup.registers i := congrFun (run_reals firstArguments _) i
         _ = s.registers i := congrFun (run_reals setupArguments _) i

end NLAStructuredGeneratorColumnTrace
