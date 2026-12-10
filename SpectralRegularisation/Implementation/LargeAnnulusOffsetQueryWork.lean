module

public import SpectralRegularisation.Implementation.LargeAnnulusQueryCallWork

@[expose] public section

/-! Charged preparation followed by an actual second or third query. The
explicit local centre bound is to be discharged by the ordinary-input
iteration theorem from the first computed shell and norm(C)<=3. No query
trace or prescribed root order is an input. The prefix proof pattern is
attributed reuse of SmallAnnulusCountNormalizedOffsetQueryWork. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOffsetQuery
open Polynomial DeterministicSpectralRegularisation NLALargeAnnulusIterationProgram
  NLALargeAnnulusPreparation NLALargeAnnulusQueryCall
open scoped BigOperators

theorem real_query_step (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (roots : Fin m → ℂ) (initial start : MachineState)
    (h : QueryFacts radix m B source arena p roots c initial start)
    (hp : start.pc=address radix 1)
    (hOffset : ‖c+((2*start.registers 1:ℝ):ℂ)‖ ≤ 16) :
    ∃ newRoots : Fin m → ℂ, ∃ ticks final,
      execute (iterationProgram radix) ticks start=some final ∧ ticks ≤ queryClock radix m B+15 ∧
      QueryFacts radix m B source arena p newRoots
        (c+((2*start.registers 1:ℝ):ℂ)) initial final ∧
      final.pc=nextAddress radix 2 final ∧
      (⟨final.registers 4700,final.registers 4701⟩ : ℂ)=c ∧
      final.registers 4702=start.registers 1 ∧ final.registers 4704=start.registers 0 := by
  let reset : MachineState:={start with pc:=0}
  let out:=NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  have hCache : NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase reset :=
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl)
  obtain ⟨hM,hSource,hArena,hB,hCentre,hSaved0,hSaved1,hSaved2,hSaved4⟩:=
    realOffsetState_values m source arena B out.leftBase out.rightBase reset hCache
  obtain ⟨hRun,hHalt⟩:=realOffsetProgram_execute reset rfl
  let ready:=returned radix 1 (realOffsetState reset)
  have hPrepare : execute (iterationProgram radix) 14 start=some ready :=
    execute_call radix 1 realOffsetProgram (by decide) rfl start (realOffsetState reset)
      hp 13 hRun hHalt
  have hReadyPc : ready.pc=address radix 2:=returned_sequential radix 1 (by decide) _
  have hReadyCentre : (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=
      c+((2*start.registers 1:ℝ):ℂ) := by
    change (⟨(realOffsetState reset).registers 0,(realOffsetState reset).registers 1⟩ : ℂ)=_
    rw [hCentre]
    exact congrArg (fun z : ℂ => z+((2*start.registers 1:ℝ):ℂ)) h.centre
  obtain ⟨newRoots,qTicks,final,hQuery,hClock,hFacts,hPc,hFrame⟩:=
    query_call radix 2 m B source arena (Or.inr (Or.inl rfl)) hRadix hm p _ hMonic hDegree
      hDisk hOffset hSeparate ready hReadyPc hM hSource hArena hB hReadyCentre h.words
  have hFrames:=realOffsetState_frames reset
  have hPrefixIndices (i : ℕ) (hi : 4805 ≤ i) : ready.indices i=initial.indices i :=
    (hFrames.1 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.index_frame i hi)
  have hPrefixReals (i : ℕ) (hi : 4800 ≤ i) : ready.registers i=initial.registers i :=
    (hFrames.2 i (by omega) (Or.inr (by omega))).trans (h.real_frame i hi)
  have hFinal0 : final.registers 4700=start.registers 4600 :=
    (hFrame 4700 (by decide) (by decide) (by decide)).trans hSaved0
  have hFinal1 : final.registers 4701=start.registers 4601 :=
    (hFrame 4701 (by decide) (by decide) (by decide)).trans hSaved1
  refine ⟨newRoots,14+qTicks,final,?_,by omega,
    hFacts.prefix h.memory_frame hPrefixIndices hPrefixReals,hPc,?_,?_,?_⟩
  · rw [execute_add,hPrepare,Option.bind_some]
    exact hQuery
  · rw [hFinal0,hFinal1]
    exact h.centre
  · exact (hFrame 4702 (by decide) (by decide) (by decide)).trans hSaved2
  · exact (hFrame 4704 (by decide) (by decide) (by decide)).trans hSaved4

theorem imaginary_query_step (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (p : ℂ[X]) (c : ℂ) (r0 : ℝ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (roots : Fin m → ℂ) (initial start : MachineState)
    (h : QueryFacts radix m B source arena p roots (c+((2*r0:ℝ):ℂ)) initial start)
    (hp : start.pc=address radix 3)
    (hSavedC : (⟨start.registers 4700,start.registers 4701⟩ : ℂ)=c)
    (hSavedR : start.registers 4702=r0)
    (hOffset : ‖c+Complex.I*((2*r0:ℝ):ℂ)‖ ≤ 16) :
    ∃ newRoots : Fin m → ℂ, ∃ ticks final,
      execute (iterationProgram radix) ticks start=some final ∧ ticks ≤ queryClock radix m B+13 ∧
      QueryFacts radix m B source arena p newRoots (c+Complex.I*((2*r0:ℝ):ℂ)) initial final ∧
      final.pc=nextAddress radix 4 final ∧
      (⟨final.registers 4700,final.registers 4701⟩ : ℂ)=c ∧
      final.registers 4702=r0 ∧ final.registers 4704=start.registers 4704 ∧
      final.registers 4705=start.registers 0 ∧ final.registers 4706=start.registers 1 := by
  let reset : MachineState:={start with pc:=0}
  let out:=NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  have hCache : NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase reset :=
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl)
  obtain ⟨hM,hSource,hArena,hB,hCentre,hKeep0,hKeep1,hKeep2,hKeep4,hSaved5,hSaved6⟩:=
    imaginaryOffsetState_values m source arena B out.leftBase out.rightBase reset hCache
  obtain ⟨hRun,hHalt⟩:=imaginaryOffsetProgram_execute reset rfl
  let ready:=returned radix 3 (imaginaryOffsetState reset)
  have hPrepare : execute (iterationProgram radix) 12 start=some ready :=
    execute_call radix 3 imaginaryOffsetProgram (by decide) rfl start (imaginaryOffsetState reset)
      hp 11 hRun hHalt
  have hReadyPc : ready.pc=address radix 4:=returned_sequential radix 3 (by decide) _
  have hReadyCentre : (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=
      c+Complex.I*((2*r0:ℝ):ℂ) := by
    change (⟨(imaginaryOffsetState reset).registers 0,(imaginaryOffsetState reset).registers 1⟩ : ℂ)=_
    rw [hCentre]
    change (⟨start.registers 4700,start.registers 4701⟩ : ℂ)+
      Complex.I*((2*start.registers 4702:ℝ):ℂ)=_
    rw [hSavedC,hSavedR]
  obtain ⟨newRoots,qTicks,final,hQuery,hClock,hFacts,hPc,hFrame⟩:=
    query_call radix 4 m B source arena (Or.inr (Or.inr rfl)) hRadix hm p _ hMonic hDegree
      hDisk hOffset hSeparate ready hReadyPc hM hSource hArena hB hReadyCentre h.words
  have hFrames:=imaginaryOffsetState_frames reset
  have hPrefixIndices (i : ℕ) (hi : 4805 ≤ i) : ready.indices i=initial.indices i :=
    (hFrames.1 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.index_frame i hi)
  have hPrefixReals (i : ℕ) (hi : 4800 ≤ i) : ready.registers i=initial.registers i :=
    (hFrames.2 i (by omega) (by omega) (by omega) (by omega)).trans (h.real_frame i hi)
  have hFinal0 : final.registers 4700=start.registers 4700 :=
    (hFrame 4700 (by decide) (by decide) (by decide)).trans hKeep0
  have hFinal1 : final.registers 4701=start.registers 4701 :=
    (hFrame 4701 (by decide) (by decide) (by decide)).trans hKeep1
  refine ⟨newRoots,12+qTicks,final,?_,by omega,
    hFacts.prefix h.memory_frame hPrefixIndices hPrefixReals,hPc,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hPrepare,Option.bind_some]
    exact hQuery
  · rw [hFinal0,hFinal1]
    exact hSavedC
  · exact ((hFrame 4702 (by decide) (by decide) (by decide)).trans hKeep2).trans hSavedR
  · exact (hFrame 4704 (by decide) (by decide) (by decide)).trans hKeep4
  · exact (hFrame 4705 (by decide) (by decide) (by decide)).trans hSaved5
  · exact (hFrame 4706 (by decide) (by decide) (by decide)).trans hSaved6

end NLALargeAnnulusOffsetQuery
end
