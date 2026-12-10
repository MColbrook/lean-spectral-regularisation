module

public import SpectralRegularisation.Implementation.StructuredInverseDFSHalfWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSFirstPrefixWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSNodeFramesWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSReturnTraceWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSFirstDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode NLAStructuredInverseDFSNodeFrames
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSFirstPrefix

def stageArguments (stage : ℕ) : List Assignment := [.literal 6001 stage]

def firstDescentSources : List Program := halfSources++firstPrefixSources++[program (stageArguments 1)]++descentSources

theorem stage_controls (N n w base current stage cursor depth : ℕ) (s : MachineState)
    (h : Controls N n w base current cursor depth s) :
    Controls N n w base stage cursor depth (run (stageArguments stage) {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simpa [stageArguments,run,applyAssignment,value,destination] using
      (by first | exact h.dimension | exact h.half | exact h.width | exact h.base_eq | exact h.zero | exact h.two)
  · simp [stageArguments,run,applyAssignment,value,destination]
  · simpa [stageArguments,run,applyAssignment,value,destination] using h.cursor_eq
  · simpa [stageArguments,run,applyAssignment,value,destination] using h.depth_eq
  · simpa [stageArguments,run,applyAssignment,value,destination] using h.one

theorem stage_cache (N n w base stage : ℕ) (s : MachineState) (hCache : CacheValues N n w base s) :
    CacheValues N n w base (run (stageArguments stage) {s with pc:=0}) := by
  intro pair hp
  apply (run_index_outside (stageArguments stage) {s with pc:=0} pair.1 ?_).trans (hCache pair hp)
  have hBounds := NLAStructuredInverseDFSGatherProgram.cache_bounds N n w base pair hp
  simp [stageArguments,destination]
  omega

/-- A complete ordinary-input internal entry constructs the child data,
sets the return stage, stores the real-word relative frame and descends.
The recursive child execution itself is deliberately not a premise or conclusion. -/
theorem first_descent_trace (n w base cursor depth : ℕ) (s : MachineState)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3 ≤ base) :
    ∃ ticks final, ChainExecution firstDescentSources s ticks final ∧
      ticks  ≤  firstPrefixClock n w+3*n+35 ∧
      EntryInputs n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) (cursor+3) (depth+1) final ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) final.memory ∧
      Gathered n w base s.memory final.memory ∧
      (∀ i < 3, final.memory (cursor+i)=([n+n,1,n].getD i 0 : ℝ)) ∧
      (∀ x, (x < inputEnd (n+n) w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)  ≤  x) →
        (x < cursor ∨ cursor+3 ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨halved,heHalf,hHalved,hmHalf,hrHalf,hiHalf⟩ := half_trace n w base cursor depth s h
  have hInputHalf : NodeInput (n+n) w base halved.memory := by rw [hmHalf];exact hInput
  obtain ⟨tPrefix,prepared,hePrefix,htPrefix,hChild,hG,hCorePrefix,hCachePrefix,hmPrefix,hiCorePrefix,hiPrefix,hrPrefix⟩ :=
    first_prefix_trace n w base halved hHalved.toCoreInputs hInputHalf
  have hControlsPrefix := Controls.transfer_core (n+n) n w base 0 cursor depth hHalved hiCorePrefix
  let staged := run (stageArguments 1) {prepared with pc:=0}
  obtain ⟨heStage,hhStage,hpStage⟩ := program_correct (stageArguments 1) {prepared with pc:=0} rfl
  have hStaged := stage_controls (n+n) n w base 0 1 cursor depth prepared hControlsPrefix
  have hCacheStaged := stage_cache (n+n) n w base 1 prepared hCachePrefix
  obtain ⟨final,heDescent,hFinal,hWords,hmDescent,hiDescent,hrDescent⟩ :=
    descent_trace (n+n) n w base 1 cursor depth staged hStaged hCacheStaged
  have hHigh (x : ℕ) (hx : base ≤ x) : final.memory x=prepared.memory x :=
    (hmDescent x (Or.inr (by omega))).trans (congrFun (run_memory (stageArguments 1) _) x)
  have hBaseChild : base ≤ NLAStructuredInverseDFSLayout.childBase (n+n) n w base := by
    rw [childBase_formula]
    omega
  have hChildFinal := NodeInput.high_transfer n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)
    prepared.memory final.memory hChild (by intro x hx;exact hHigh x (hBaseChild.trans hx))
  have hGFinal := Gathered.high_transfer n w base halved.memory prepared.memory final.memory hG hHigh
  rw [hmHalf] at hGFinal
  have hTraceStage := ChainExecution.cons (program (stageArguments 1)) [] prepared staged staged 1 0 heStage hhStage (ChainExecution.nil staged)
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heHalf hePrefix) hTraceStage) heDescent
  refine ⟨(3*n+10)+tPrefix+2+23,final,?_,by omega,?_,hChildFinal,hGFinal,hWords,?_,?_,?_⟩
  · simpa only [firstDescentSources,List.append_assoc] using hAll
  · exact ⟨hFinal.dimension,hFinal.width,hFinal.base_eq,hFinal.cursor_eq,hFinal.depth_eq,hFinal.stage_eq,hFinal.zero,hFinal.one,hFinal.two⟩
  · intro x hx hOutside
    exact (hmDescent x hOutside).trans ((congrFun (run_memory (stageArguments 1) _) x).trans
      ((hmPrefix x hx).trans (congrFun hmHalf x)))
  · intro i hlo
    apply (hiDescent i hlo).trans
    apply (run_index_outside (stageArguments 1) {prepared with pc:=0} i ?_).trans
    exact (hiPrefix i hlo).trans (hiHalf i hlo)
    simp [stageArguments,destination]
    omega
  · intro i hlo
    exact (hrDescent i (by omega)).trans ((congrFun (run_reals (stageArguments 1) _) i).trans
      ((hrPrefix i hlo).trans (congrFun hrHalf i)))

end NLAStructuredInverseDFSFirstDescent
