module

public import SpectralRegularisation.Implementation.RootFactorMergeDataWork

@[expose] public section

/-! Local sequential compiler contract for the actual array merge. The inner
trace premise is discharged by the two ordinary-input terminal clients; the
outer rescale execution is derived here from its ordinary source words.
The original outer source may lie below or above the complete output buffer.
+This same-code strengthening permits stable parent output below child scratch. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorMerge
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree

theorem merge_with_inner_separated (first : Program) (m k outer out top phase : ℕ) (hk : k ≤ m)
    (hSeparate : outer+2*(m-k) ≤ out ∨ out+2*m ≤ outer) (words : ℕ→ℂ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 33300=m) (hK : initial.indices 32009=k)
    (hOuter : initial.indices 19=outer) (hOut : initial.indices 20=out)
    (hTop : initial.indices 33304=top) (hPhase : initial.indices 33305=phase)
    (innerTicks : ℕ) (inner : MachineState)
    (hInnerRun : execute first innerTicks (firstInput initial)=some inner)
    (hInnerHalt : Halted first inner)
    (I : InnerResult k out words (firstInput initial) inner) :
    ∃ ticks final,execute (mergeProgram first) ticks initial=some final ∧
      Halted (mergeProgram first) final ∧ final.pc=mergeSize first ∧
      ticks ≤ innerTicks+23*(m-k)+59 ∧
      final.indices 18=m ∧ final.indices 19=out ∧ final.indices 20=out+2*m ∧
      final.indices 5=top ∧ final.indices 33000=phase ∧
      (∀ j<k,readComplex final.memory out j=words j) ∧
      (∀ j<m-k,readComplex final.memory (out+2*k) j=2*readComplex initial.memory outer j) ∧
      (∀ x,x<out ∨ out+2*m ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run setupAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct setupAssignments {initial with pc:=0} rfl
  have hMem1 : r1.memory=initial.memory := run_memory setupAssignments {initial with pc:=0}
  have hReal1 : r1.registers=initial.registers := run_reals setupAssignments {initial with pc:=0}
  let r2:=centred {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=centre_execute {r1 with pc:=0} rfl
  have hRun3 : execute first innerTicks {r2 with pc:=0}=some inner := hInnerRun
  have hCache2:=setup_cache m k outer out top phase initial hM hK hOuter hOut hTop hPhase
  have hCache3 : Cache m k outer out top phase inner := hCache2.transfer I.index_frame
  let r4:=run outerAssignments {inner with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct outerAssignments {inner with pc:=0} rfl
  obtain ⟨hN4,hSource4,hTarget4⟩:=outer_values m k outer out top phase {inner with pc:=0}
    (hCache3.transfer (fun _ _ _=>rfl))
  have hCache4 : Cache m k outer out top phase r4 :=
    hCache3.transfer (fun i hi _=>outer_high_frame {inner with pc:=0} i hi)
  have hMem4 : r4.memory=inner.memory := run_memory outerAssignments {inner with pc:=0}
  have hReal4 : r4.registers=inner.registers := run_reals outerAssignments {inner with pc:=0}
  obtain ⟨outerTicks,r5,hRun5,hHalt5,hPc5,hClock5,hN5,hTarget5,hFront5,hWords5,hMem5,hIndex5,hReal5⟩:=
    NLARootRescaledCopy.rescaleProgram_correct (m-k) outer (out+2*k) (by
        rcases hSeparate with h|h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega))
      {r4 with pc:=0} rfl hN4 hSource4 hTarget4
  have hCache5 : Cache m k outer out top phase r5 := hCache4.transfer hIndex5
  let r6:=run finishAssignments {r5 with pc:=0}
  obtain ⟨hRun6,hHalt6,hPc6⟩:=program_correct finishAssignments {r5 with pc:=0} rfl
  obtain ⟨hCount6,hOut6,hFront6,hArena6,hTop6,hPhase6⟩:=finish_values m k outer out top phase
    {r5 with pc:=0} (hCache5.transfer (fun _ _ _=>rfl))
  have hMem6 : r6.memory=r5.memory := run_memory finishAssignments {r5 with pc:=0}
  have hReal6 : r6.registers=r5.registers := run_reals finishAssignments {r5 with pc:=0}
  let ticks:=13+1+(2+1+(innerTicks+1+(3+1+(outerTicks+1+(6+1+0)))))
  have hTrace : ChainExecution (mergeSources first) initial ticks r6 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hInnerHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
      (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5
      (ChainExecution.cons _ _ _ _ _ _ _ hRun6 hHalt6 (ChainExecution.nil r6))))))
  let final : MachineState:={r6 with pc:=mergeSize first}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (mergeProgram first) ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] (mergeSize first)
    simpa [mergeProgram,mergeSources,hInitial,final] using h
  have hEnd : out+2*k+2*(m-k)=out+2*m := by omega
  have hFirstMem : (firstInput initial).memory=initial.memory := (firstInput_values initial).2.2.2.2.2
  have hInnerPrefix : ∀ x,x<out → inner.memory x=initial.memory x := by
    intro x hx
    exact (I.memory_frame x (Or.inl hx)).trans (congrFun hFirstMem x)
  refine ⟨ticks,final,hAll,merge_halted first final rfl,rfl,by dsimp [ticks];omega,
    hCount6,hOut6,hFront6,hTop6,hPhase6,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hPreserve : readComplex r5.memory out j=readComplex inner.memory out j := by
      apply readComplex_before r5.memory inner.memory out k (out+2*k) (by omega)
      · intro x hx
        exact (hMem5 x (Or.inl hx)).trans (congrFun hMem4 x)
      · exact hj
    change readComplex r6.memory out j=_
    rw [hMem6]
    exact hPreserve.trans (I.values j hj)
  · intro j hj
    have hSource : readComplex r4.memory outer j=readComplex initial.memory outer j := by
      rw [hMem4]
      apply Complex.ext
      · change inner.memory (outer+2*j)=initial.memory (outer+2*j)
        exact (I.memory_frame _ (by rcases hSeparate with h|h <;> omega)).trans (congrFun hFirstMem _)
      · change inner.memory (outer+2*j+1)=initial.memory (outer+2*j+1)
        exact (I.memory_frame _ (by rcases hSeparate with h|h <;> omega)).trans (congrFun hFirstMem _)
    change readComplex r6.memory (out+2*k) j=_
    rw [hMem6]
    exact (hWords5 j hj).trans (by rw [hSource])
  · intro x hx
    have hOut5 : x<out+2*k ∨ out+2*k+2*(m-k) ≤ x := by
      rw [hEnd];rcases hx with hx|hx <;> omega
    have hOutI : x<out ∨ out+2*k ≤ x := by rcases hx with hx|hx <;> omega
    exact (congrFun hMem6 x).trans ((hMem5 x hOut5).trans ((congrFun hMem4 x).trans
      ((I.memory_frame x hOutI).trans (congrFun hFirstMem x))))
  · intro i hi
    have hFirstIndex : (firstInput initial).indices i=initial.indices i := by
      change r1.indices i=initial.indices i
      exact assignment_high_frame setupAssignments (Or.inl rfl) {initial with pc:=0} i hi
    exact (assignment_high_frame finishAssignments (Or.inr (Or.inr rfl)) {r5 with pc:=0} i hi).trans
      ((hIndex5 i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans
      ((outer_high_frame {inner with pc:=0} i (by omega)).trans
      ((I.index_frame i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans hFirstIndex)))
  · intro i hi
    have hFirstReal : (firstInput initial).registers i=initial.registers i := by
      change (centred {r1 with pc:=0}).registers i=initial.registers i
      simpa [centred,Function.update_of_ne (by omega : i≠8),Function.update_of_ne (by omega : i≠9)] using congrFun hReal1 i
    exact (congrFun hReal6 i).trans ((hReal5 i (by omega)).trans
      ((congrFun hReal4 i).trans ((I.real_frame i (by omega)).trans hFirstReal)))

end NLARootFactorMerge
end
