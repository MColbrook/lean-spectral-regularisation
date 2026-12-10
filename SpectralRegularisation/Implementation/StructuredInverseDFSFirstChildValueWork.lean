module

public import SpectralRegularisation.Implementation.StructuredInverseDFSFirstDescentWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSBasicCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSFirstChildValue
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherSteps NLAStructuredInverseDFSPreparationTrace
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode NLAStructuredInverseDFSNodeFrames
  NLAStructuredInverseDFSChildCopyFold NLAStructuredInverseDFSChildModel
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSFirstPrefix NLAStructuredInverseDFSFirstDescent

theorem first_prefix_value_trace (n w base : ℕ) (s : MachineState)
    (hCore : CoreInputs (n+n) n w base s) (hInput : NodeInput (n+n) w base s.memory) :
    ∃ ticks final, ChainExecution firstPrefixSources s ticks final ∧ ticks ≤ firstPrefixClock n w ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) final.memory ∧
      readRect final.memory (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) n n=
        NLAMatrixMemoryRefinement.readBlock s.memory base (n+n) n 0 0 ∧
      Gathered n w base s.memory final.memory ∧ CoreInputs (n+n) n w base final ∧
      CacheValues (n+n) n w base final ∧
      (∀ x, x < inputEnd (n+n) w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t1,ready,he1,ht1,hViews1,hCore1,hCache1,hm1,hiCore1,hi1,hr1⟩ :=
    preparation_trace (n+n) n w base rfl s hCore
  have hG := gathered_of_views n w base s.memory ready.memory hViews1
  have hSource := first_source_certificate n w base s.memory ready.memory hInput hG
    (by intro x hlo hx;exact hm1 x (Or.inl hx))
  obtain ⟨t2,final,he2,ht2,hViews2,hCore2,hCache2,hm2,hiCore2,hi2,hr2⟩ :=
    child_copy_trace (n+n) n w base rfl false ready hCore1 hCache1
  have hChild := copied_node_certificate (n+n) n w base false ready.memory final.memory hSource hViews2
  have hChildA := hViews2 0 (by simp [NLAStructuredInverseDFSChildCopyProgram.steps])
  change readRect final.memory (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) n n=
    readRect ready.memory (principal (n+n) n w base) n n at hChildA
  have hChildM := hChildA.trans hG.principal_eq
  have hChildLow (x : ℕ) (hx : x < NLAStructuredInverseDFSLayout.childBase (n+n) n w base) :
      final.memory x=ready.memory x := hm2 x (Or.inl hx)
  have hViewsFinal : ∀ step ∈ NLAStructuredInverseDFSGatherSteps.steps,
      readRect final.memory (stepDestination (n+n) n w base step) (stepRows n w step) n =
        NLAStructuredInverseDFSGatherCall.stridedRect s.memory (stepSource (n+n) n w base step) (stepRows n w step) (n+n) n := by
    intro step hStep
    have hEnd := (step_destination_bounds (n+n) n w base step).2.trans (firstBase_le_child (n+n) n w base)
    rw [NLASkinnyDenseSetup.readRect_low_frame ready.memory final.memory _ _ _
      (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) hEnd hChildLow]
    exact hViews1 step hStep
  have hRaw : inputEnd (n+n) w base ≤ NLAStructuredInverseDFSLayout.childBase (n+n) n w base := by
    have hb := NLAStructuredInverseDFSChildCopySteps.source_before_child (n+n) n w base rfl false 0
    change inputEnd (n+n) w base+2*n*n ≤ NLAStructuredInverseDFSLayout.childBase (n+n) n w base at hb
    omega
  refine ⟨t1+t2,final,NLAMatrixLinearForms.chainExecution_append he1 he2,Nat.add_le_add ht1 ht2,
    hChild,hChildM,gathered_of_views n w base s.memory final.memory hViewsFinal,hCore2,hCache2,?_,?_,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact (hm2 x (Or.inl (hx.trans_le hRaw))).trans (hm1 x (Or.inl hx))
    · have hStop : firstBase (n+n) n w base ≤ x :=
        (firstBase_le_child (n+n) n w base).trans ((by dsimp [inputEnd,inputNodes,inputV,inputU];omega :
          NLAStructuredInverseDFSLayout.childBase (n+n) n w base ≤
            inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)).trans hx)
      exact (hm2 x (Or.inr hx)).trans (hm1 x (Or.inr hStop))
  · intro i hlo hhi;exact (hiCore2 i hlo (by omega)).trans (hiCore1 i hlo hhi)
  · intro i hlo;exact (hi2 i hlo).trans (hi1 i hlo)
  · intro i hlo;exact (hr2 i hlo).trans (hr1 i hlo)


theorem first_descent_value_trace (n w base cursor depth : ℕ) (s : MachineState)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3 ≤ base) :
    ∃ ticks final, ChainExecution firstDescentSources s ticks final ∧
      ticks  ≤  firstPrefixClock n w+3*n+35 ∧
      EntryInputs n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) (cursor+3) (depth+1) final ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) final.memory ∧
      readRect final.memory (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) n n=
        NLAMatrixMemoryRefinement.readBlock s.memory base (n+n) n 0 0 ∧
      Gathered n w base s.memory final.memory ∧
      (∀ i < 3, final.memory (cursor+i)=([n+n,1,n].getD i 0 : ℝ)) ∧
      (∀ x, (x < inputEnd (n+n) w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)  ≤  x) →
        (x < cursor ∨ cursor+3 ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨halved,heHalf,hHalved,hmHalf,hrHalf,hiHalf⟩ := half_trace n w base cursor depth s h
  have hInputHalf : NodeInput (n+n) w base halved.memory := by rw [hmHalf];exact hInput
  obtain ⟨tPrefix,prepared,hePrefix,htPrefix,hChild,hChildA,hG,hCorePrefix,hCachePrefix,hmPrefix,hiCorePrefix,hiPrefix,hrPrefix⟩ :=
    first_prefix_value_trace n w base halved hHalved.toCoreInputs hInputHalf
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
  have hChildRead := readRect_high_frame prepared.memory final.memory
    (NLAStructuredInverseDFSLayout.childBase (n+n) n w base)
    (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) n n le_rfl
    (by intro x hx;exact hHigh x (hBaseChild.trans hx))
  have hChildAFinal := hChildRead.trans hChildA
  rw [hmHalf] at hChildAFinal
  have hGFinal := Gathered.high_transfer n w base halved.memory prepared.memory final.memory hG hHigh
  rw [hmHalf] at hGFinal
  have hTraceStage := ChainExecution.cons (program (stageArguments 1)) [] prepared staged staged 1 0 heStage hhStage (ChainExecution.nil staged)
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heHalf hePrefix) hTraceStage) heDescent
  refine ⟨(3*n+10)+tPrefix+2+23,final,?_,by omega,?_,hChildFinal,hChildAFinal,hGFinal,hWords,?_,?_,?_⟩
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


end NLAStructuredInverseDFSFirstChildValue
