module

public import SpectralRegularisation.Implementation.RootSmallPreparationProgramWork

@[expose] public section

/-! Complete ordinary-input execution of the small split search, including
the requested-precision calculation. QueryFacts below is used only for its
final-state geometric/coefficient data: its self-frames are reflexive. The
actual original-input frames are stated separately at the enclosing ABI's
40000/6200 register thresholds, because the parent cache is written here.
This endpoint does not execute factor recovery or a recursive root child. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSmallPreparationExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLARootRecursiveFrames NLARootSmallPreparationProgram
  NLARootPrecisionProgram NLAUniformMatrixScheduler NLASmallAnnulusCountNormalizedQueryCall

def preparationClock (radix m b : ℕ) : ℕ :=
  NLASmallAnnulusCountNormalizedRoot.clock radix m (precisionB m b)+
    13*Nat.clog 2 (precisionB m b+4)+74

theorem query_at_final {radix m B source arena : ℕ} {p : ℂ[X]} {roots : Fin m → ℂ}
    {centre : ℂ} {initial final : MachineState}
    (h : QueryFacts radix m B source arena p roots centre initial final) (pc : ℕ) :
    QueryFacts radix m B source arena p roots centre {final with pc:=pc} {final with pc:=pc} := by
  refine ⟨h.factor,h.order,h.unit,h.left,h.right,
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl),
    h.centre,h.endpoints,h.lower_monotone,h.upper_monotone,h.words,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  exact h.geometric

structure Output (radix m b source arena : ℕ) (p : ℂ[X]) (roots : Fin m → ℂ)
    (centre : ℂ) (initial final : MachineState) : Prop where
  query : QueryFacts radix m (precisionB m b) source arena p roots centre final final
  centre_bound : ‖centre‖ ≤ 9
  success : final.indices 3=1 ∨ final.indices 3=2
  cache : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) final
  budget : final.indices 33309=precisionB m b
  query_degree : final.indices 30000=m
  query_source : final.indices 30001=source
  query_arena : final.indices 30002=arena
  query_budget : final.indices 30003=precisionB m b
  eta : final.registers 6000=NLARootRadiusEndpoints.threshold (precisionB m b)
  accuracy : final.registers 6001=NLARootRadiusEndpoints.threshold (precisionB m b)/(100*((m+3:ℕ):ℝ))
  memory_frame : ∀ x,x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m (precisionB m b) arena ≤ x →
    final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem Output.pc_transfer {radix m b source arena : ℕ} {p : ℂ[X]} {roots : Fin m → ℂ}
    {centre : ℂ} {initial final : MachineState}
    (h : Output radix m b source arena p roots centre initial final) (inputPC outputPC : ℕ) :
    Output radix m b source arena p roots centre {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨query_at_final h.query outputPC,h.centre_bound,h.success,h.cache,h.budget,
    h.query_degree,h.query_source,h.query_arena,h.query_budget,h.eta,h.accuracy,
    h.memory_frame,h.index_frame,h.real_frame⟩

theorem preparationProgram_correct (radix m b source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ roots : Fin m → ℂ,∃ centre : ℂ,∃ ticks final,
      execute (preparationProgram radix) ticks initial=some final ∧
      Halted (preparationProgram radix) final ∧ final.pc=preparationSize radix ∧
      ticks ≤ preparationClock radix m b ∧ Output radix m b source arena p roots centre initial final := by
  let r1:=run parentAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct parentAssignments {initial with pc:=0} rfl
  have hCache1 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r1 := by
    simpa only [hM,hBits,hSource,hArena] using parent_cache {initial with pc:=0}
  let r2:=run precisionAssignments {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2,hPc2⟩:=program_correct precisionAssignments {r1 with pc:=0} rfl
  obtain ⟨hMP,hDP,hSP,hBP⟩:=precision_values m b source arena (initial.indices 5) (initial.indices 33000)
    {r1 with pc:=0} hCache1
  have hCache2 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r2 := by
    apply parent_cache_transfer _ _ _ _ _ _ r1 r2 hCache1
    intro i hi
    exact assignment_cache_frame precisionAssignments (Or.inl rfl) {r1 with pc:=0} i hi
  obtain ⟨tp,r3,hRun3,hHalt3,hPc3,hClock3,hBudget3,hChild3,hCount3,hDegree3,hEta03,hEta3,
    hAccuracy3,hMemory3,hSmall3,hIndex3,hReal3⟩:=
    NLARootPrecisionExecution.precisionProgram_correct m 0 (m+3) b (by omega)
      {r2 with pc:=0} rfl hMP hDP hSP hBP
  have hCache3 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r3 := by
    apply parent_cache_transfer _ _ _ _ _ _ r2 r3 hCache2
    intro i hi
    apply hIndex3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let r4:=savedPrecision {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4⟩:=savePrecision_execute {r3 with pc:=0} rfl
  obtain ⟨hEta4,hAccuracy4,hMemory4,hIndex4,hReal4⟩:=savePrecision_fields {r3 with pc:=0}
  have hCache4 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r4 := hCache3
  let r5:=run searchAssignments {r4 with pc:=0}
  obtain ⟨hRun5,hHalt5,hPc5⟩:=program_correct searchAssignments {r4 with pc:=0} rfl
  obtain ⟨hM5,hSource5,hArena5,hB5,hBudget5,hQM5,hQS5,hQA5,hQB5⟩:=
    search_values m b source arena (initial.indices 5) (initial.indices 33000) (precisionB m b)
      {r4 with pc:=0} hCache4 hBudget3
  have hCache5 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r5 := by
    apply parent_cache_transfer _ _ _ _ _ _ r4 r5 hCache4
    intro i hi
    exact assignment_cache_frame searchAssignments (Or.inr rfl) {r4 with pc:=0} i hi
  have hMemory5 : r5.memory=initial.memory :=
    (run_memory searchAssignments {r4 with pc:=0}).trans (hMemory4.trans (hMemory3.trans
      ((run_memory precisionAssignments {r1 with pc:=0}).trans (run_memory parentAssignments {initial with pc:=0}))))
  obtain ⟨roots,centre,ts,r6,hRun6,hHalt6,hPc6,hClock6,hNorm6,hFacts6,hFlags6⟩:=
    NLASmallAnnulusCountNormalizedRoot.smallProgram_correct radix m (precisionB m b) source arena hRadix hm hSmall
      p hMonic hDegree hDisk hSeparate {r5 with pc:=0} rfl hM5 hSource5 hArena5 hB5
      (by simpa only [hMemory5] using hWords)
  let ticks:=7+1+(5+1+(tp+1+(2+1+(8+1+(ts+1+0)))))
  have hTrace : ChainExecution (preparationSources radix) initial ticks r6 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
      (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5
      (ChainExecution.cons _ _ _ _ _ _ _ hRun6 hHalt6 (ChainExecution.nil r6))))))
  let final : MachineState:={r6 with pc:=preparationSize radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (preparationProgram radix) ticks initial=some final := by
    simpa only [hInitial] using preparation_trace_executes radix initial r6 ticks hTrace
  have hCache6 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) final := by
    apply parent_cache_transfer _ _ _ _ _ _ r5 final hCache5
    intro i hi
    apply hFacts6.index_frame
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have hReal5 : ∀ i,6200 ≤ i → r5.registers i=initial.registers i := by
    intro i hi
    exact (congrFun (run_reals searchAssignments {r4 with pc:=0}) i).trans
      ((hReal4 i hi).trans ((hReal3 i (by omega)).trans
      ((congrFun (run_reals precisionAssignments {r1 with pc:=0}) i).trans
      (congrFun (run_reals parentAssignments {initial with pc:=0}) i))))
  have hClock3' : tp ≤ 13*Nat.clog 2 (precisionB m b+4)+46 := by
    simpa [ceilInput] using hClock3
  refine ⟨roots,centre,ticks,final,hAll,preparation_halted radix final rfl,rfl,?_,?_⟩
  · dsimp [ticks,preparationClock]
    omega
  · refine ⟨query_at_final hFacts6 (preparationSize radix),hNorm6,hFlags6,hCache6,
      (hFacts6.index_frame 33309 (by decide)).trans hBudget5,
      (hFacts6.index_frame 30000 (by decide)).trans hQM5,
      (hFacts6.index_frame 30001 (by decide)).trans hQS5,
      (hFacts6.index_frame 30002 (by decide)).trans hQA5,
      (hFacts6.index_frame 30003 (by decide)).trans hQB5,?_,?_,?_,?_,?_⟩
    · exact (hFacts6.real_frame 6000 (by decide)).trans
        ((congrFun (run_reals searchAssignments {r4 with pc:=0}) 6000).trans (hEta4.trans hEta3))
    · exact (hFacts6.real_frame 6001 (by decide)).trans
        ((congrFun (run_reals searchAssignments {r4 with pc:=0}) 6001).trans (hAccuracy4.trans hAccuracy3))
    · intro x hx
      exact (hFacts6.memory_frame x hx).trans (congrFun hMemory5 x)
    · intro i hi
      exact (hFacts6.index_frame i (by omega)).trans
        ((assignment_index_frame searchAssignments (Or.inr rfl) {r4 with pc:=0} i hi).trans
        ((congrFun hIndex4 i).trans ((hIndex3 i (by omega)).trans
        ((assignment_index_frame precisionAssignments (Or.inl rfl) {r1 with pc:=0} i hi).trans
        (assignments_index_frame parentAssignments (Or.inl rfl) {initial with pc:=0} i hi)))))
    · intro i hi
      exact (hFacts6.real_frame i (by omega)).trans (hReal5 i hi)

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m b source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m) (hSmall : m ≤ 200)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ roots : Fin m → ℂ,∃ centre : ℂ,∃ ticks final,
      execute (embedProgram before (preparationProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (preparationProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+preparationSize radix ∧ ticks ≤ preparationClock radix m b ∧
      Output radix m b source arena p roots centre initial final := by
  obtain ⟨roots,centre,ticks,result,hRun,hHalt,hPc,hClock,hOutput⟩:=preparationProgram_correct radix m b source arena
    hRadix hm hSmall p hMonic hDegree hDisk hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before (preparationProgram radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hAll
  have hOut:=hOutput.pc_transfer initial.pc (before.length+result.pc)
  have hInitial : {{initial with pc:=0} with pc:=initial.pc}=initial := by cases initial;rfl
  rw [hInitial] at hOut
  exact ⟨roots,centre,ticks,relocateState before.length result,hAll,embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hOut⟩

end NLARootSmallPreparationExecution
end
