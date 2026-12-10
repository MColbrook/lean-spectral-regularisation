module

public import SpectralRegularisation.Implementation.StructuredInversePaddingSetupWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingSecond
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInversePaddingProgram NLAStructuredInversePaddingSetup NLAStructuredInverseDFSLayout
  NLAStructuredInverseRawInput NLARectangularCropRoot NLAStructuredNodeExtensionValues

def secondEnd (n N w v base : ℕ) : ℕ :=
  NLAStructuredGeneratorColumnProgram.finish n N w v (inputV N w base)+inputEnd N w base

/-- The remaining four actual calls construct the right generator and append
distinct nodes; original ordinary node words are protected during the work. -/
theorem second_trace (n N w a u v nodes base : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Caches n N w a u v nodes base s) (hNodeSeparate : nodes+2*n ≤ base) :
    ∃ ticks final, ChainExecution (sources.drop 5) s ticks final ∧
      ticks ≤ NLAStructuredGeneratorColumnProgram.clock n N w+(12*n+9*(N-n)+26)+13 ∧
      Caches n N w a u v nodes base final ∧
      readRect final.memory (inputV N w base) w N=
        NLAStructuredInversePaddingDisplacement.paddedV n N w hN (readRect s.memory v w n) ∧
      nodeList final.memory (inputNodes N w base) N=
        NLAStructuredInversePaddingAlgebra.extendedNodes n N hN (nodeList s.memory nodes n) ∧
      (∀ x, x < inputV N w base ∨ secondEnd n N w v base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6700 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let vReady := run vArguments {s with pc:=0}
  obtain ⟨heVArgs,hhVArgs,hpVArgs⟩ := program_correct vArguments {s with pc:=0} rfl
  obtain ⟨hV,hVCaches⟩ := v_values n N w a u v nodes base s h
  obtain ⟨tV,padded,heV,hhV,hpV,htV,hvV,hmV,hiV,hrV⟩ :=
    NLAStructuredGeneratorColumnRoot.columnProgram_correct n N w v (inputV N w base) hN
      {vReady with pc:=0} rfl ⟨hV.old_rows,hV.new_rows,hV.width,hV.source_eq,hV.output_eq⟩
  have hPaddedCaches : Caches n N w a u v nodes base padded :=
    Caches.transfer n N w a u v nodes base hVCaches (by intro i hi;exact hiV i (by omega))
  let nodeReady := run nodeArguments {padded with pc:=0}
  obtain ⟨heNodeArgs,hhNodeArgs,hpNodeArgs⟩ := program_correct nodeArguments {padded with pc:=0} rfl
  obtain ⟨hNodes,hNodeCaches⟩ := node_values n N w a u v nodes base padded hPaddedCaches
  have hNodeSeparate' : nodes+2*n ≤ inputNodes N w base := by
    dsimp [inputNodes,inputV,inputU]
    omega
  obtain ⟨tNode,final,heNode,hhNode,hpNode,htNode,hOld,hNew,hmNode,hiNode,hrNode⟩ :=
    NLAStructuredNodeExtensionRoot.extensionProgram_correct n N nodes (inputNodes N w base) hN
      {nodeReady with pc:=0} rfl ⟨hNodes.old_count,hNodes.new_count,hNodes.source_eq,hNodes.destination_eq⟩ hNodeSeparate'
  have hFinalCaches : Caches n N w a u v nodes base final :=
    Caches.transfer n N w a u v nodes base hNodeCaches (by intro i hi;exact hiNode i (by omega))
  have hNodeTail := ChainExecution.cons NLAStructuredNodeExtensionProgram.extensionProgram []
    nodeReady final final tNode 0 heNode hhNode (ChainExecution.nil final)
  have hNodeArgsTail := ChainExecution.cons (program nodeArguments) _ padded nodeReady final 4 _
    heNodeArgs hhNodeArgs hNodeTail
  have hVTail := ChainExecution.cons NLAStructuredGeneratorColumnProgram.columnProgram _ vReady padded final tV _
    heV hhV hNodeArgsTail
  have hAll := ChainExecution.cons (program vArguments) _ s vReady final 5 _ heVArgs hhVArgs hVTail
  have hmVArgs : vReady.memory=s.memory := run_memory vArguments _
  have hmNodeArgs : nodeReady.memory=padded.memory := run_memory nodeArguments _
  have hVAfter : readRect final.memory (inputV N w base) w N=readRect padded.memory (inputV N w base) w N := by
    apply readRect_prefix padded.memory final.memory (inputV N w base) w N (inputNodes N w base)
    · dsimp [inputNodes];nlinarith
    · intro x hx
      exact (hmNode x (Or.inl hx)).trans (congrFun hmNodeArgs x)
  have hvV' : readRect padded.memory (inputV N w base) w N=
      NLAStructuredInversePaddingDisplacement.paddedV n N w hN (readRect s.memory v w n) := by
    simpa only [hmVArgs] using hvV
  have hOldOriginal : ∀ j<2*n, final.memory (inputNodes N w base+j)=s.memory (nodes+j) := by
    intro j hj
    have hPrefix : nodes+j < inputV N w base := by dsimp [inputV,inputU];omega
    exact (hOld j hj).trans ((congrFun hmNodeArgs (nodes+j)).trans
      ((hmV (nodes+j) (Or.inl hPrefix)).trans (congrFun hmVArgs (nodes+j))))
  refine ⟨tV+tNode+13,final,?_,by omega,hFinalCaches,hVAfter.trans hvV',
    extension_words n N nodes (inputNodes N w base) hN s.memory final.memory hOldOriginal hNew,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · intro x hx
    have hOutV : x < inputV N w base ∨ NLAStructuredGeneratorColumnProgram.finish n N w v (inputV N w base) ≤ x := by
      dsimp [secondEnd] at hx
      omega
    have hOutNodes : x < inputNodes N w base ∨ inputNodes N w base+2*N ≤ x := by
      dsimp [secondEnd,inputEnd,inputNodes] at hx ⊢
      omega
    exact (hmNode x hOutNodes).trans ((congrFun hmNodeArgs x).trans
      ((hmV x hOutV).trans (congrFun hmVArgs x)))
  · intro i hi
    calc final.indices i = nodeReady.indices i := hiNode i (by omega)
         _ = padded.indices i := argument_frame nodeArguments (by decide) padded i hi
         _ = vReady.indices i := hiV i (by omega)
         _ = s.indices i := argument_frame vArguments (by decide) s i hi
  · intro i hi
    calc final.registers i = nodeReady.registers i := hrNode i hi
         _ = padded.registers i := congrFun (run_reals nodeArguments _) i
         _ = vReady.registers i := hrV i hi
         _ = s.registers i := congrFun (run_reals vArguments _) i

end NLAStructuredInversePaddingSecond
