module

/- Separately versioned count-slot normalization. Reuses ROOT SmallAnnulusOffsetQueryWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.SmallAnnulusCountNormalizedQueryCallWork

@[expose] public section

/-! Composed actual offset preparation and query execution. The real step
derives its centre bound from the first computed shell. The imaginary step
is a helper with explicit saved-word and centre-bound premises; the whole
ordinary-input controller must establish those from the first two calls. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusCountNormalizedOffsetQuery
open Polynomial DeterministicSpectralRegularisation NLASmallAnnulusCountNormalizedProgram
  NLASmallAnnulusOffset NLASmallAnnulusCountNormalizedQueryCall NLARootShellMass NLASmallAnnulusShell
open scoped BigOperators

theorem real_query_step (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (roots : Fin m → ℂ) (initial start : MachineState)
    (h : QueryFacts radix m B source arena p roots (rootMean roots) initial start)
    (hThin : start.indices 3=0) (hp : start.pc=address radix 1) :
    ∃ newRoots : Fin m → ℂ, ∃ ticks final,
      execute (smallProgram radix) ticks start=some final ∧ ticks ≤ queryClock radix m B+14 ∧
      QueryFacts radix m B source arena p newRoots
        (rootMean roots+((2*start.registers 1:ℝ):ℂ)) initial final ∧
      final.pc=nextAddress radix 2 final ∧
      ‖rootMean roots+((2*start.registers 1:ℝ):ℂ)‖ ≤ 9 ∧
      (⟨final.registers 4700,final.registers 4701⟩ : ℂ)=rootMean roots ∧
      final.registers 4702=start.registers 1 := by
  let reset : MachineState:={start with pc:=0}
  let out:=NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  have hCache : NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase reset :=
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl)
  obtain ⟨hM,hSource,hArena,hB,hCentre,hSaved0,hSaved1,hSaved2⟩:=
    realOffsetState_values m source arena B out.leftBase out.rightBase reset hCache
  obtain ⟨hRun,hHalt⟩:=realOffsetProgram_execute reset rfl
  let ready:=returned radix 1 (realOffsetState reset)
  have hPrepare : execute (smallProgram radix) 13 start=some ready :=
    execute_call radix 1 realOffsetProgram (by decide) rfl start (realOffsetState reset)
      hp 12 hRun hHalt
  have hReadyPc : ready.pc=address radix 2:=returned_sequential radix 1 (by decide) _
  have hReadyCentre : (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=
      rootMean roots+((2*start.registers 1:ℝ):ℂ) := by
    change (⟨(realOffsetState reset).registers 0,(realOffsetState reset).registers 1⟩ : ℂ)=_
    rw [hCentre]
    exact congrArg (fun z : ℂ => z+((2*start.registers 1:ℝ):ℂ)) h.centre
  have hBound := (offset_centres_norm_le_nine hm roots h.unit _ start h.old_geometric hThin).1
  have hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex ready.memory source i=p.coeff i := h.words
  obtain ⟨newRoots,qTicks,final,hQuery,hClock,hFacts,hPc,hFrame⟩:=
    offset_query_call radix 2 m B source arena (Or.inl rfl) hRadix hm hSmall p _ hMonic hDegree
      hDisk (hBound.trans (by norm_num)) hSeparate ready hReadyPc hM hSource hArena hB hReadyCentre hWords
  have hPrefixMemory : ∀ x, x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
      ready.memory x=initial.memory x := h.memory_frame
  have hFrames:=realOffsetState_frames reset
  have hPrefixIndices (i : ℕ) (hi : 4805 ≤ i) : ready.indices i=initial.indices i :=
    (hFrames.2.1 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.index_frame i hi)
  have hPrefixReals (i : ℕ) (hi : 4800 ≤ i) : ready.registers i=initial.registers i :=
    (hFrames.2.2 i (by omega) (Or.inr (by omega))).trans (h.real_frame i hi)
  have hSavedFinal0 : final.registers 4700=start.registers 4600 :=
    (hFrame 4700 (by decide) (by decide) (by decide)).trans hSaved0
  have hSavedFinal1 : final.registers 4701=start.registers 4601 :=
    (hFrame 4701 (by decide) (by decide) (by decide)).trans hSaved1
  have hSavedFinal2 : final.registers 4702=start.registers 1 :=
    (hFrame 4702 (by decide) (by decide) (by decide)).trans hSaved2
  refine ⟨newRoots,13+qTicks,final,?_,by omega,
    hFacts.prefix hPrefixMemory hPrefixIndices hPrefixReals,hPc,hBound,?_,hSavedFinal2⟩
  · rw [execute_add,hPrepare,Option.bind_some]
    exact hQuery
  · rw [hSavedFinal0,hSavedFinal1]
    exact h.centre

theorem imaginary_query_step (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (roots : Fin m → ℂ) (currentCentre baseCentre : ℂ) (radius : ℝ)
    (initial start : MachineState)
    (h : QueryFacts radix m B source arena p roots currentCentre initial start)
    (hp : start.pc=address radix 3)
    (hSaved : (⟨start.registers 4700,start.registers 4701⟩ : ℂ)=baseCentre)
    (hRadius : start.registers 4702=radius)
    (hBound : ‖baseCentre+Complex.I*((2*radius:ℝ):ℂ)‖ ≤ 9) :
    ∃ newRoots : Fin m → ℂ, ∃ ticks final,
      execute (smallProgram radix) ticks start=some final ∧ ticks ≤ queryClock radix m B+11 ∧
      QueryFacts radix m B source arena p newRoots
        (baseCentre+Complex.I*((2*radius:ℝ):ℂ)) initial final ∧ final.pc=address radix 5 := by
  let reset : MachineState:={start with pc:=0}
  let out:=NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  have hCache : NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase reset :=
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl)
  obtain ⟨hM,hSource,hArena,hB,hCentre,hSaved0,hSaved1,hSaved2⟩:=
    imaginaryOffsetState_values m source arena B out.leftBase out.rightBase reset hCache
  obtain ⟨hRun,hHalt⟩:=imaginaryOffsetProgram_execute reset rfl
  let ready:=returned radix 3 (imaginaryOffsetState reset)
  have hPrepare : execute (smallProgram radix) 10 start=some ready :=
    execute_call radix 3 imaginaryOffsetProgram (by decide) rfl start (imaginaryOffsetState reset)
      hp 9 hRun hHalt
  have hReadyPc : ready.pc=address radix 4:=returned_sequential radix 3 (by decide) _
  have hReadyCentre : (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=
      baseCentre+Complex.I*((2*radius:ℝ):ℂ) := by
    change (⟨(imaginaryOffsetState reset).registers 0,(imaginaryOffsetState reset).registers 1⟩ : ℂ)=_
    rw [hCentre]
    change (⟨start.registers 4700,start.registers 4701⟩ : ℂ)+Complex.I*((2*start.registers 4702:ℝ):ℂ)=_
    rw [hSaved,hRadius]
  have hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex ready.memory source i=p.coeff i := h.words
  obtain ⟨newRoots,qTicks,final,hQuery,hClock,hFacts,hPc,hFrame⟩:=
    offset_query_call radix 4 m B source arena (Or.inr rfl) hRadix hm hSmall p _ hMonic hDegree
      hDisk (hBound.trans (by norm_num)) hSeparate ready hReadyPc hM hSource hArena hB hReadyCentre hWords
  have hPrefixMemory : ∀ x, x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
      ready.memory x=initial.memory x := h.memory_frame
  have hFrames:=imaginaryOffsetState_frames reset
  have hPrefixIndices (i : ℕ) (hi : 4805 ≤ i) : ready.indices i=initial.indices i :=
    (hFrames.2.1 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.index_frame i hi)
  have hPrefixReals (i : ℕ) (hi : 4800 ≤ i) : ready.registers i=initial.registers i :=
    (hFrames.2.2 i (by omega) (by omega)).trans (h.real_frame i hi)
  refine ⟨newRoots,10+qTicks,final,?_,by omega,
    hFacts.prefix hPrefixMemory hPrefixIndices hPrefixReals,?_⟩
  · rw [execute_add,hPrepare,Option.bind_some]
    exact hQuery
  · exact hPc.trans (by simp [nextAddress])

end NLASmallAnnulusCountNormalizedOffsetQuery
end
