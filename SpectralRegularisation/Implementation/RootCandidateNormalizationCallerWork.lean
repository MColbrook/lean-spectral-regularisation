module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationMarshalWork

@[expose] public section

/-! Executed candidate-ABI normalization. The original right and left arrays
are read through actual Nat15/16 pointers. Only the right columns are claimed
as the candidate basis; the auxiliary scaled left array is not an inverse.
All seven setup and four restoration instructions and three call transfers
are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationCaller
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLASourceDiagonalisationAccuracy
  NLARootSeedPhysicalGramVector NLARootCandidateNormalizationMarshal
open scoped Matrix.Norms.L2Operator

def sources : List Program := [NLANaturalIndexCode.program prepareAssignments,
  NLARootCandidateNormalizationExecution.program,NLANaturalIndexCode.program finishAssignments]

def size : ℕ := (sources.map List.length).sum

def program : Program := chainCode sources 0 size++[.halt]

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hX : initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (D : SourceData (initial.indices 0) 1 1) (z : Fin (initial.indices 0) → ℂ)
    (hWords : ∀ i j : Fin (initial.indices 0),
      NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 15) (initial.indices 0) i j=
        sourceRight D (z j) 0 i 0)
    (hAccuracy : ∀ j,‖z j-D.μ j‖ ≤ D.H⁻¹^(60*initial.indices 0)) :
    ∃ (ticks : ℕ) (final : MachineState) (C : Choices D z),
      execute program ticks initial=some final ∧ Halted program final ∧ final.pc=size ∧
      ticks ≤ 1200*(initial.indices 0+1)^2 ∧
      final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
      final.indices 2=initial.indices 2 ∧ final.indices 4500=initial.indices 4500 ∧
      final.indices 91084=initial.indices 91084 ∧ final.indices 91085=initial.indices 91085 ∧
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
        (i < 122000 ∨ 122200 ≤ i) →
        i≠91088 → i≠91089 → i≠91090 → i≠91091 → final.indices i=initial.indices i) ∧
      (∀ i,79 ≤ i → final.registers i=initial.registers i) ∧
      (∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a) := by
  obtain ⟨heP,hhP,_⟩:=NLANaturalIndexCode.program_correct prepareAssignments {initial with pc:=0} rfl
  have hPX : (prepared initial).indices 91084+2*((prepared initial).indices 0*(prepared initial).indices 0)
      ≤ (prepared initial).indices 31 := by
    change initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31
    exact hX
  have hPY : (prepared initial).indices 91085+2*((prepared initial).indices 0*(prepared initial).indices 0)
      ≤ (prepared initial).indices 31 := by
    change initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31
    exact hY
  have hSource : ∀ i j : Fin ((prepared initial).indices 0),
      NLARootSeedColumnNormalization.sourceX (prepared initial) i j=sourceRight D (z j) 0 i 0 := by
    intro i j
    change NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 15)
      (initial.indices 0) i j=sourceRight D (z j) 0 i 0
    exact hWords i j
  obtain ⟨tN,done,C,heN,hhN,hpcN,htN,h0,hBits,hOut,hRows,hFactors,hEnd,hFront,
    hBasis,hEstimate,hPositive,hWindow,hMeta,hHigh,hReals,hMemory⟩:=
      NLARootCandidateNormalizationExecution.program_correct {prepared initial with pc:=0}
        rfl hPX hPY D z hSource hAccuracy
  have hSaved (i : ℕ) (hi : 122000 ≤ i) (hj : i < 122200) :
      done.indices i=(prepared initial).indices i :=
    hHigh i (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
  have hZero : done.indices 122090=0 :=
    (hSaved _ (by decide) (by decide)).trans (prepared_values initial).2.2.2.2.2.2.2.1
  obtain ⟨h1,h2,h84,h85⟩:=finished_values done hZero
  have h1' : (finished done).indices 1=initial.indices 1 :=
    h1.trans ((hSaved _ (by decide) (by decide)).trans (prepared_values initial).2.2.2.2.2.2.2.2.2.2.1)
  have h2' : (finished done).indices 2=initial.indices 2 :=
    h2.trans ((hSaved _ (by decide) (by decide)).trans (prepared_values initial).2.2.2.2.2.2.2.2.2.2.2)
  have h84' : (finished done).indices 91084=initial.indices 91084 :=
    h84.trans ((hSaved _ (by decide) (by decide)).trans (prepared_values initial).2.2.2.2.2.2.2.2.1)
  have h85' : (finished done).indices 91085=initial.indices 91085 :=
    h85.trans ((hSaved _ (by decide) (by decide)).trans (prepared_values initial).2.2.2.2.2.2.2.2.2.1)
  obtain ⟨heF,hhF,_⟩:=NLANaturalIndexCode.program_correct finishAssignments {done with pc:=0} rfl
  have h7 : execute (NLANaturalIndexCode.program prepareAssignments) 7 {initial with pc:=0}=
      some (prepared initial) := by simpa only [prepared,lengths.1] using heP
  have h4 : execute (NLANaturalIndexCode.program finishAssignments) 4 {done with pc:=0}=
      some (finished done) := by simpa only [finished,lengths.2] using heF
  let ticks:=7+1+(tN+1+(4+1+0))
  have hTrace : ChainExecution sources initial ticks (finished done) :=
    .cons _ _ initial (prepared initial) (finished done) 7 _ h7 hhP
      (.cons _ _ (prepared initial) done (finished done) tN _ heN hhN
        (.cons _ [] done (finished done) (finished done) 4 0 h4 hhF (.nil (finished done))))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial (finished done) ticks hp hTrace
  let final : MachineState := {finished done with pc:=size}
  have hI (i : ℕ) (hi : i ∉ [1,2,91084,91085]) : final.indices i=done.indices i :=
    finished_frame done i hi
  have hM : final.memory=done.memory := finished_memory done
  have hR : final.registers=done.registers := finished_reals done
  refine ⟨ticks,final,C,he,program_halted final rfl,rfl,?_,?_,h1',h2',?_,h84',h85',
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ticks ≤ 1200*(initial.indices 0+1)^2
    have hBound : tN ≤ 1100*(initial.indices 0+1)^2:=htN
    have hOne : 1 ≤ (initial.indices 0+1)^2:=one_le_pow₀ (by omega : 1 ≤ initial.indices 0+1)
    dsimp [ticks]
    nlinarith only [hBound,hOne]
  · exact (hI _ (by decide)).trans h0
  · exact (hI _ (by decide)).trans hBits
  · exact (hI _ (by decide)).trans hOut
  · exact (hI _ (by decide)).trans hRows
  · exact (hI _ (by decide)).trans hFactors
  · exact (hI _ (by decide)).trans hEnd
  · rw [hI 31 (by decide),hI 91091 (by decide)]
    exact hFront
  · rw [hM,hI 91088 (by decide)]
    exact hBasis
  · rw [hM,hI 91090 (by decide)]
    exact hEstimate
  · intro j
    rw [hM,hI 91090 (by decide)]
    exact hPositive j
  · intro j
    rw [hM,hI 91088 (by decide)]
    exact hWindow j
  · intro i hi hj h31
    exact (hI i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans
      ((hMeta i hi hj h31).trans
        (prepared_frame initial i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)))
  · intro i hi hNorm hOwn h88 h89 h90 h91
    by_cases he84 : i=91084
    · subst i
      exact h84'
    by_cases he85 : i=91085
    · subst i
      exact h85'
    exact (hI i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans
      ((hHigh i hi hNorm h88 h89 h90 h91).trans
        (prepared_frame initial i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)))
  · intro i hi
    rw [hR]
    exact (hReals i hi).trans (congrFun (prepared_reals initial) i)
  · intro a ha
    rw [hM]
    apply Eq.trans _ (congrFun (prepared_memory initial) a)
    apply hMemory a
    rcases ha with ha|ha
    · exact Or.inl ha
    · right
      rw [hI 31 (by decide)] at ha
      exact ha

end NLARootCandidateNormalizationCaller
end
