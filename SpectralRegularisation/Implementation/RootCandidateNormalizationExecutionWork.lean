module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationPrefixWork
public import SpectralRegularisation.Implementation.RootCandidateNormalizationPostChoicesWork

@[expose] public section

/-! Actual normalization and metadata restoration for resolvent candidate
columns. The computed source accuracy supplies every nonzero-column guard.
Stored norm factors determine Choices and the physical normalized basis.
The scaled auxiliary row array is not asserted to be its inverse. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalization NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA
open scoped Matrix.Norms.L2Operator

def sources : List Program := [NLARootCandidateNormalizationPrefix.program,
  NLANaturalIndexCode.program NLARootSeedColumnNormalizationAllocatedProgram.restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def program : Program := chainCode sources 0 size++[.halt]

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem source_columns_nonzero (initial : MachineState)
    (D : SourceData (initial.indices 0) 1 1) (z : Fin (initial.indices 0) → ℂ)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) 0 i 0)
    (hAccuracy : ∀ j,‖z j-D.μ j‖ ≤ D.H⁻¹^(60*initial.indices 0)) :
    ∀ j : Fin (initial.indices 0),
      matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j≠0 := by
  intro j hzero
  rw [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix] at hzero
  have hR : sourceRight D (z j) 0=0 := by
    ext i k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    have hi:=congrArg (fun v : EuclideanSpace ℂ (Fin (initial.indices 0))=>v i) hzero
    change sourceX initial i j=0 at hi
    exact (hWords i j).symm.trans hi
  exact (NLARootInitialCandidateNonzero.nonzero_at_query D j (z j) (hAccuracy j)).1 hR

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hX : initial.indices 91084+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91085+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (D : SourceData (initial.indices 0) 1 1) (z : Fin (initial.indices 0) → ℂ)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) 0 i 0)
    (hAccuracy : ∀ j,‖z j-D.μ j‖ ≤ D.H⁻¹^(60*initial.indices 0)) :
    ∃ (ticks : ℕ) (final : MachineState) (C : Choices D z),
      execute program ticks initial=some final ∧ Halted program final ∧ final.pc=size ∧
      ticks ≤ 1100*(initial.indices 0+1)^2 ∧
      final.indices 0=initial.indices 0 ∧ final.indices 4500=initial.indices 4500 ∧
      final.indices 91088=initial.indices 31+6*(initial.indices 0*initial.indices 0) ∧
      final.indices 91089=initial.indices 31+4*(initial.indices 0*initial.indices 0) ∧
      final.indices 91090=initial.indices 31+8*(initial.indices 0*initial.indices 0) ∧
      final.indices 91091=initial.indices 31+8*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
      final.indices 31=final.indices 91091 ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 91088)
        (initial.indices 0)=candidateBasis C ∧
      C.estimate=(fun j=>final.memory (final.indices 91090+2*j.val)) ∧
      (∀ j : Fin (initial.indices 0),0 < final.memory (final.indices 91090+2*j.val)) ∧
      (∀ j : Fin (initial.indices 0),
        (8/9:ℝ) ≤ ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ ∧
        ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ ≤ 1) ∧
      (∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
      (∀ i,90000 ≤ i → (i < 103000 ∨ 105000 ≤ i) →
        i≠91088 → i≠91089 → i≠91090 → i≠91091 → final.indices i=initial.indices i) ∧
      (∀ i,79 ≤ i → final.registers i=initial.registers i) ∧
      (∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a) := by
  obtain ⟨tP,before,heP,hhP,hpcP,htP,hP⟩:=NLARootCandidateNormalizationPrefix.program_correct
    initial hp D.dimension hX hY (source_columns_nonzero initial D z hWords hAccuracy)
  obtain ⟨C,hEstimate,hBasis⟩:=NLARootCandidateNormalizationPostChoices.choices_of_post hP D z hWords
  obtain ⟨done,heS,hhS,hC,hS,hF,hM,hEq⟩:=setter_correct (initial.indices 0) (initial.indices 31)
    initial before NLARootSeedColumnNormalizationAllocatedProgram.restoreAssignments (by simp)
      hP.cache hP.storage
  have hValues : done.indices 0=initial.indices 0 ∧ done.indices 4500=initial.indices 4500 ∧
      done.indices 31=before.indices 104166 ∧ done.indices 91088=before.indices 104164 ∧
      done.indices 91089=before.indices 104163 ∧ done.indices 91090=before.indices 104165 ∧
      done.indices 91091=before.indices 104166 := by
    rw [hEq]
    exact restore_values initial {before with pc:=0} (hP.cache.transfer (fun _ _=>rfl))
  rcases hValues with ⟨h0,hBits,hFront,hOut,hRows,hFactors,hEnd⟩
  have hx:=hOut.trans hP.storage.right
  have hy:=hRows.trans hP.storage.dual
  have hf:=hFactors.trans hP.storage.factors
  have hePtr:=hEnd.trans hP.storage.frontier
  have hfr:=hFront.trans hP.storage.frontier
  have he27 : execute (NLANaturalIndexCode.program
      NLARootSeedColumnNormalizationAllocatedProgram.restoreAssignments) 27
        {before with pc:=0}=some done := by
    simpa only [NLARootSeedColumnNormalizationAllocatedProgram.assignment_lengths.2.2.2.2.2] using heS
  have hReset : {initial with pc:=0}=initial := by rw [←hp]
  have heP0 : execute NLARootCandidateNormalizationPrefix.program tP {initial with pc:=0}=some before := by
    rw [hReset];exact heP
  let ticks : ℕ := tP+1+(27+1+0)
  have hTrace : ChainExecution sources initial ticks done :=
    .cons _ _ initial before done tP (27+1+0) heP0 hhP
      (.cons _ [] before done done 27 0 he27 hhS (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial done ticks hp hTrace
  let final : MachineState := {done with pc:=size}
  have hFrame:=hP.frame.trans hF
  refine ⟨ticks,final,C,he,program_halted final rfl,rfl,?_,h0,hBits,hx,hy,hf,hePtr,
    hfr.trans hePtr.symm,?_,?_,?_,?_,?_,?_,hFrame.reals,?_⟩
  · dsimp [ticks]
    have hOne : 1 ≤ (initial.indices 0+1)^2 :=
      one_le_pow₀ (by omega : 1 ≤ initial.indices 0+1)
    nlinarith only [htP,hOne]
  · change NLAMatrixMemoryRefinement.readMatrix done.memory (done.indices 91088) (initial.indices 0)=_
    rw [hx,hM];exact hBasis
  · change C.estimate=(fun j=>done.memory (done.indices 91090+2*j.val))
    rw [hf,hM];exact hEstimate
  · intro j
    change 0 < done.memory (done.indices 91090+2*j.val)
    rw [hf,hM];exact hP.factor_positive j
  · intro j
    change (8/9:ℝ) ≤ ‖matrixColumn (initial.indices 0) (done.indices 91088) done.memory j‖ ∧ _
    rw [hx,hM];exact hP.column_window j
  · intro i hi hj h31
    change done.indices i=initial.indices i
    rw [hEq]
    exact restore_metadata initial {before with pc:=0} (hP.cache.transfer (fun _ _=>rfl)) i hi hj h31
  · intro i hi hout h88 h89 h90 h91
    exact hFrame.indices i ⟨hi,hout,h88,h89,h90,h91⟩
  · intro a ha
    rcases ha with ha|ha
    · exact hFrame.memory a (Or.inl ha)
    · apply hFrame.memory a
      right
      change done.indices 31 ≤ a at ha
      simpa only [hfr] using ha

end NLARootCandidateNormalizationExecution
end
