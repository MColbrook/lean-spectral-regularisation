module

public import SpectralRegularisation.Implementation.ComplexMedianCallsWork
public import SpectralRegularisation.Implementation.ComplexMedianDataWork
public import SpectralRegularisation.Implementation.ComplexMedianMemoryWork

@[expose] public section

/-! End-to-end executed coordinate median from ordinary complex words.
Every intermediate count, address, sorted word and middle index is derived
by the fixed153-entry program. The four-array scratch arena is arbitrary.
The only nonempty-list promise is explicit, for callers to discharge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLAComplexMedianExecution
open DeterministicSpectralRegularisation NLARealRegisterFrames
  NLAComplexMedianProgram NLAComplexMedianCalls NLAComplexMedianData NLAComplexMedianMemory
  NLAComplexProjectionMemory NLARealMergeMemory

theorem medianProgram_correct (source arena : ℕ) (xs : List ℂ) (hPos : 0 < xs.length)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=xs.length)
    (hS : s.indices 15=source) (hA : s.indices 16=arena)
    (hRead : ReadsComplex s.memory source xs) (hFresh : source+2*xs.length ≤ arena) :
    ∃ ticks final, execute medianProgram ticks s=some final ∧ Halted medianProgram final ∧
      final.pc=152 ∧ final.indices 0=xs.length ∧ final.indices 15=source ∧ final.indices 16=arena ∧
      final.registers 8=(NLACoordinateMedian.centre xs).re ∧
      final.registers 9=(NLACoordinateMedian.centre xs).im ∧ ReadsComplex final.memory source xs ∧
      (∀ a, (a < arena ∨ arena+4*xs.length ≤ a) → final.memory a=s.memory a) ∧
      (∀ r, 5111 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r=s.registers r) ∧
      ticks ≤ 2*(Nat.clog 2 xs.length*(36*xs.length+7))+12*xs.length+51 := by
  have hC0:=initialized_cache s xs.length source arena hN hS hA
  obtain ⟨ha0,ha15,ha16,ha17⟩:=initialized_args s xs.length source arena hN hS hA
  obtain ⟨tp,p,heP,hpcP,hNP,hReP,hImP,_,hOutP,hIP,_,htP⟩:=
    project_call source arena xs (initialized s) rfl ha0 ha15 ha16 ha17 hRead hFresh
  have hCP : Cache xs.length source arena p :=
    cache_of_frame _ _ _ _ _ hC0 (fun i hi => hIP i (by omega))
  have hNH : (beforeHalf p).indices 0=xs.length := by simp [beforeHalf,hCP.count,hCP.zero]
  obtain ⟨th,h,heH,hpcH,hMiddle,hNHF,hMemH,_,hIH,htH⟩:=
    half_call xs.length (beforeHalf p) rfl hNH
  have hCH : Cache xs.length source arena h :=
    cache_of_frame _ _ _ _ _ (beforeHalf_cache _ _ _ p hCP) (fun i hi => hIH i (by omega))
  obtain ⟨hr0,hr15,hr16,hrMiddle⟩:=beforeRealSort_args _ _ _ h hCH hMiddle
  have hRealInput : Reads (beforeRealSort h).memory arena (xs.map Complex.re) := by
    change Reads h.memory arena (xs.map Complex.re)
    rw [hMemH]
    exact hReP
  have hImagInput : Reads (beforeRealSort h).memory (arena+2*xs.length) (xs.map Complex.im) := by
    change Reads h.memory (arena+2*xs.length) (xs.map Complex.im)
    rw [hMemH]
    exact hImP
  obtain ⟨tr,r,heR,hpcR,hReadR,hPtrR,hOutR,hIR,_,htR⟩:=
    sort_call 37 (Or.inl rfl) arena (arena+xs.length) (xs.map Complex.re) (beforeRealSort h) rfl
      (by simpa only [List.length_map] using hr0) hr15 hr16 hRealInput
      (Or.inr (by simp only [List.length_map];omega))
  have hCR : Cache xs.length source arena r :=
    cache_of_frame _ _ _ _ _ (beforeRealSort_cache _ _ _ h hCH) (fun i hi => hIR i (Or.inr hi))
  have hMidR : r.indices 5106=xs.length/2 := (hIR 5106 (Or.inr (by decide))).trans hrMiddle
  have hImagR : Reads r.memory (arena+2*xs.length) (xs.map Complex.im) :=
    reads_imag_after_real_sort (beforeRealSort h).memory r.memory arena xs hImagInput
      (by simpa only [List.length_map] using hOutR)
  have hFrameR : ∀ a, (a < arena ∨ arena+xs.length ≤ a) →
      (a < arena+xs.length ∨ arena+xs.length+xs.length ≤ a) → r.memory a=p.memory a := by
    intro a ha hb
    exact (hOutR a (by simpa only [List.length_map] using ha)
      (by simpa only [List.length_map] using hb)).trans (congrArg (fun memory => memory a) hMemH)
  obtain ⟨hi0,hi15,hi16,hiMiddle,hiPointer⟩:=beforeImagSort_args _ _ _ r hCR
  obtain ⟨ti,i,heI,hpcI,hReadI,_,hOutI,hII,_,htI⟩:=
    sort_call 93 (Or.inr rfl) (arena+2*xs.length) (arena+3*xs.length)
      (xs.map Complex.im) (beforeImagSort r) rfl
      (by simpa only [List.length_map] using hi0) hi15 hi16 hImagR
      (Or.inr (by simp only [List.length_map];omega))
  have hCI : Cache xs.length source arena i :=
    cache_of_frame _ _ _ _ _ (beforeImagSort_cache _ _ _ r hCR) (fun j hj => hII j (Or.inr hj))
  have hMidI : i.indices 5106=xs.length/2 :=
    (hII 5106 (Or.inr (by decide))).trans (hiMiddle.trans hMidR)
  have hPtrI : i.indices 5107=r.indices 5002 := (hII 5107 (Or.inr (by decide))).trans hiPointer
  have hReadRealFinal : Reads i.memory (r.indices 5002)
      ((xs.map Complex.re).mergeSort (fun u v => decide (u ≤ v))) :=
    reads_real_after_imag_sort (beforeImagSort r).memory i.memory arena (r.indices 5002) xs
      hPtrR hReadR (by simpa only [List.length_map] using hOutI)
  have hReLoad : i.memory (i.indices 5107+i.indices 5106)=NLACoordinateMedian.median (xs.map Complex.re) := by
    rw [hPtrI,hMidI]
    exact (hReadRealFinal (xs.length/2) (by simp only [List.length_mergeSort,List.length_map];omega)).trans
      (by simpa only [List.length_map] using (median_eq_getD (xs.map Complex.re) (by simpa using hPos)).symm)
  have hImLoad : i.memory (i.indices 5002+i.indices 5106)=NLACoordinateMedian.median (xs.map Complex.im) := by
    rw [hMidI]
    exact (hReadI (xs.length/2) (by simp only [List.length_mergeSort,List.length_map];omega)).trans
      (by simpa only [List.length_map] using (median_eq_getD (xs.map Complex.im) (by simpa using hPos)).symm)
  have hOutside : ∀ a, (a < arena ∨ arena+4*xs.length ≤ a) → i.memory a=s.memory a :=
    outside_four_arrays s.memory p.memory r.memory i.memory arena xs.length hOutP hFrameR
      (by simpa only [List.length_map,beforeImagSort] using hOutI)
  have hTrace : execute medianProgram (9+tp+1+th+4+tr+4+ti+7) s=some (finished i) := by
    simp only [Nat.add_assoc]
    rw [execute_add,initialize_execute s hpc,Option.bind_some,
      execute_add,heP,Option.bind_some,
      execute_add,beforeHalf_execute p hpcP,Option.bind_some,
      execute_add,heH,Option.bind_some,
      execute_add,beforeRealSort_execute h hpcH,Option.bind_some,
      execute_add,heR,Option.bind_some,
      execute_add,beforeImagSort_execute r (by simpa using hpcR),Option.bind_some,
      execute_add,heI,Option.bind_some]
    exact finished_execute i (by simpa using hpcI)
  have hSource : ReadsComplex (finished i).memory source xs := by
    intro j hj
    constructor
    · change i.memory (source+2*j)=(xs.getD j 0).re
      rw [hOutside _ (Or.inl (by omega))]
      exact (hRead j hj).1
    · change i.memory (source+2*j+1)=(xs.getD j 0).im
      rw [hOutside _ (Or.inl (by omega))]
      exact (hRead j hj).2
  obtain ⟨hf0,hf15,hf16⟩:=finished_args _ _ _ i hCI
  refine ⟨9+tp+1+th+4+tr+4+ti+7,finished i,hTrace,median_halted _ rfl,
    rfl,hf0,hf15,hf16,?_,?_,hSource,hOutside,?_,?_,?_⟩
  · simpa [finished,NLACoordinateMedian.centre] using hReLoad
  · simpa [finished,NLACoordinateMedian.centre] using hImLoad
  · exact execute_keeps_large_indices medianProgram 5111 _ s (finished i) median_index_writes hTrace
  · exact execute_keeps_large_reals medianProgram 10 _ s (finished i) median_real_writes hTrace
  · simp only [List.length_map] at htR htI
    omega

end NLAComplexMedianExecution
end
