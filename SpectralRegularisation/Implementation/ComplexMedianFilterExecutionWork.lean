module

public import SpectralRegularisation.Implementation.ComplexMedianFilterProgramWork

@[expose] public section

/-! Actual computed median followed by stable squared-disk filtering and
charged count/base normalization. Labels are ghost specifications only;
equal complex values may have different labels. Scratch is arbitrary.
All results and traces follow from the original ordinary source words. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLAComplexMedianFilterExecution
open DeterministicSpectralRegularisation NLAComplexMedianFilterProgram
  NLAComplexMedianProgram NLAComplexProjectionMemory
  NLAComplexDiskFilterNormalized NLAComplexDiskFilterReadback
  NLAComplexDiskFilterMemory NLAComplexDiskFilterExecution

theorem words_of_readsComplex (memory : ℕ→ℝ) (source : ℕ) (xs : List ℂ)
    (h : ReadsComplex memory source xs) : Words memory source xs := by
  intro j z hz
  have hj : j<xs.length := List.getElem?_eq_some_iff.mp hz |>.1
  have he : xs.getD j 0=z := by simp [List.getD_eq_getElem?_getD,hz]
  simpa only [he] using h j hj

theorem readsComplex_of_words (memory : ℕ→ℝ) (source : ℕ) (xs : List ℂ)
    (h : Words memory source xs) : ReadsComplex memory source xs := by
  intro j hj
  have hz : xs[j]?=some (xs.getD j 0) := by simp [List.getD_eq_getElem?_getD,hj]
  exact h j _ hz

theorem source_arena_disjoint (source arena n : ℕ) (hFresh : source+2*n≤arena) :
    Disjoint (Set.Ico source (source+2*n)) (Set.Ico arena (arena+2*n)) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  simp only [Set.mem_Ico] at ha hb
  omega

theorem medianFilterProgram_correct {α : Type*} (values : α→ℂ) (labels : List α)
    (hPos : 0<labels.length) (source arena : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hN : s.indices 0=labels.length) (hS : s.indices 15=source)
    (hA : s.indices 16=arena) (hRead : ReadsComplex s.memory source (labels.map values))
    (hFresh : source+2*labels.length≤arena) :
    let centre:=NLACoordinateMedian.centre (labels.map values)
    let kept:=NLAMedianDiskFilter.filterDisk values centre (s.registers 10) labels
    ∃ ticks final,execute medianFilterProgram ticks s=some final ∧
      Halted medianFilterProgram final ∧ final.pc=181 ∧
      ticks≤2*(Nat.clog 2 labels.length*(36*labels.length+7))+29*labels.length+64 ∧
      final.indices 0=kept.length ∧ final.indices 1=kept.length ∧
      final.indices 15=arena ∧ final.indices 16=source ∧
      (⟨final.registers 8,final.registers 9⟩:ℂ)=centre ∧
      Words final.memory arena (kept.map values) ∧
      (List.range (final.indices 0)).map (inputValue final)=kept.map values ∧
      Disjoint (Set.Ico (final.indices 15) (final.indices 15+2*final.indices 0))
        (Set.Ico (final.indices 16) (final.indices 16+2*final.indices 0)) ∧
      ReadsComplex final.memory source (labels.map values) ∧
      (∀ a,(a<arena ∨ arena+4*labels.length≤a)→final.memory a=s.memory a) ∧
      (∀ r,5111≤r→final.indices r=s.indices r) ∧
      (∀ r,10≤r→final.registers r=s.registers r) := by
  dsimp only
  obtain ⟨tm,m,heM,_,hpcM,hNM,hSM,hAM,hRe,hIm,hSource,hOutside,hIndex,hReal,htM⟩:=
    NLAComplexMedianExecution.medianProgram_correct source arena (labels.map values)
      (by simpa using hPos) s hpc (by simpa using hN) hS hA hRead (by simpa using hFresh)
  have hFirst : execute medianFilterProgram tm s=some m := by
    have he:=embedProgram_execute [] medianProgram filterTail (.indexLiteral 1 0 153) tm s m heM
    simpa [medianFilterProgram,relocateState] using he
  have hCentre : (⟨m.registers 8,m.registers 9⟩:ℂ)=NLACoordinateMedian.centre (labels.map values) := by
    exact Complex.ext hRe hIm
  have hModel : (List.range (m.indices 0)).map (inputValue m)=labels.map values := by
    apply input_model_of_words m _ hNM
    rw [hSM]
    exact words_of_readsComplex _ _ _ hSource
  have hSep : Disjoint (Set.Ico (m.indices 15) (m.indices 15+2*m.indices 0))
      (Set.Ico (m.indices 16) (m.indices 16+2*m.indices 0)) := by
    rw [hSM,hAM,hNM,List.length_map]
    exact source_arena_disjoint source arena labels.length hFresh
  obtain ⟨tf,u,heF,hStop,htF,h0,h1,h15,h16,hWords,hNext,hSepF,hOutF,hInputF,hNatF,hRealF⟩:=
    normalizedProgram_next_model_in_caller (medianProgram.take 152) [] .halt m
      (by simpa [List.length_take,medianProgram_length] using hpcM) values labels hModel hSep
  rw [←filter_embedding] at heF hStop
  have hRadius : m.registers 10=s.registers 10 := hReal 10 (by decide)
  rw [hCentre,hRadius] at h0 h1 hWords hNext hOutF
  have hK : (NLAMedianDiskFilter.filterDisk values
      (NLACoordinateMedian.centre (labels.map values)) (s.registers 10) labels).length≤labels.length := by
    exact List.length_filter_le _ _
  have hTrace : execute medianFilterProgram (tm+tf) s=some u := by
    rw [execute_add,hFirst,Option.bind_some]
    exact heF
  have hpcU : u.pc=181 := by
    have hBound : u.pc<182 := by
      have hb:=(List.getElem?_eq_some_iff.mp hStop).1
      simpa only [medianFilterProgram_length] using hb
    have hf : ∀ i : Fin 182,medianFilterProgram[i.val]?=some .halt→i.val=181 := by decide
    exact hf ⟨u.pc,hBound⟩ hStop
  refine ⟨tm+tf,u,hTrace,hStop,hpcU,?_,h0,h1,h15.trans hAM,h16.trans hSM,?_,?_,hNext,hSepF,?_,?_,?_,?_⟩
  · simp only [List.length_map] at htM hNM
    omega
  · apply Complex.ext
    · exact (hRealF 8 (by decide)).trans hRe
    · exact (hRealF 9 (by decide)).trans hIm
  · simpa only [h15,hAM] using hWords
  · intro j hj
    have hjN : j<labels.length := by simpa only [List.length_map] using hj
    constructor
    · rw [hInputF _ (by rw [hSM,hNM,List.length_map];simp only [Set.mem_Ico];omega)]
      exact (hSource j hj).1
    · rw [hInputF _ (by rw [hSM,hNM,List.length_map];simp only [Set.mem_Ico];omega)]
      exact (hSource j hj).2
  · intro a ha
    rw [hOutF a (by rw [hAM];simp only [Set.mem_Ico];omega)]
    exact hOutside a (by simpa only [List.length_map] using ha)
  · intro r hr
    exact (hNatF r (by omega)).trans (hIndex r hr)
  · intro r hr
    exact (hRealF r (by omega)).trans (hReal r hr)

end NLAComplexMedianFilterExecution
end
