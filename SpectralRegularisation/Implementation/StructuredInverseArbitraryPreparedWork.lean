module

public import SpectralRegularisation.Implementation.StructuredInverseArbitrarySetupWork
public import SpectralRegularisation.Implementation.StructuredInverseArbitraryArgumentsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryPrepared
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseArbitraryProgram NLAStructuredInverseArbitraryLayout
  NLAStructuredInverseArbitrarySetup NLAStructuredInverseArbitraryArguments
  NLAStructuredInverseRawInput NLAStructuredInversePaddingTrace NLAStructuredInverseDFSLayout

/-- The actual original-input prefix computes its own dyadic order and fresh
allocation, then produces every ordinary array required by the inverse DFS. -/
theorem prepared_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a u v nodes output : ℕ) (s : MachineState) (h : Inputs n w a u v nodes output s)
    (hRaw : RawInput n w a u v nodes s.memory) :
    let level := Nat.clog 2 n
    let N := 2^level
    let base := freshBase n w level a u v nodes output
    ∃ ticks final, ChainExecution ((sources scheme).take 5) s ticks final ∧
      ticks ≤ 3*level+40+NLAStructuredInversePaddingProgram.clock n N w ∧
      Caches n N w level a u v nodes output final ∧
      Prepared n N w a u v nodes base (Nat.le_pow_clog (by decide) n) s.memory final.memory ∧
      NLAStructuredInverseDFSNodeModel.NodeInput N w base final.memory ∧
      n ≤ N ∧ N<2*max 1 n ∧
      (∀ x, x<rawEnd n w a u v nodes output ∨
        NLAStructuredInversePaddingProgram.finish n N w v base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 7000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  dsimp only
  let level := Nat.clog 2 n
  let N := 2^level
  let base := freshBase n w level a u v nodes output
  obtain ⟨setup,hSetupTrace,hSetupCaches,hN,hBound,hmSetup,hrSetup,hiSetup⟩ :=
    setup_trace scheme n w a u v nodes output s h
  let ready := run paddingArguments {setup with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct paddingArguments {setup with pc:=0} rfl
  obtain ⟨hPad,hPadCaches⟩ := padding_values n N w level a u v nodes output setup hSetupCaches
  obtain ⟨hA,hU,hV,hNodes,hOut⟩ := rawEnd_covers n w a u v nodes output
  have hCursor : rawEnd n w a u v nodes output ≤ base := by dsimp [base,freshBase];omega
  obtain ⟨tPad,final,hePad,hhPad,hpPad,htPad,hFinalPadCaches,hPrepared,hmPad,hiPad,hrPad⟩ :=
    NLAStructuredInversePaddingRoot.paddingProgram_correct n N w a u v nodes base hN
      {ready with pc:=0} rfl ⟨hPad.old_order,hPad.new_order,hPad.width,hPad.a_eq,hPad.u_eq,hPad.v_eq,hPad.nodes_eq,hPad.base_eq⟩
      (hA.trans hCursor) (hU.trans hCursor) (hV.trans hCursor) (hNodes.trans hCursor)
  have hFinalCaches : Caches n N w level a u v nodes output final :=
    Caches.transfer n N w level a u v nodes output hPadCaches (by intro i hi;exact hiPad i (by omega))
  have hPadTail := ChainExecution.cons NLAStructuredInversePaddingProgram.paddingProgram []
    ready final final tPad 0 hePad hhPad (ChainExecution.nil final)
  have hArgsTail := ChainExecution.cons (program paddingArguments) _ setup ready final 8 _ heArgs hhArgs hPadTail
  have hAll := NLAMatrixLinearForms.chainExecution_append hSetupTrace hArgsTail
  have hmArgs : ready.memory=setup.memory := run_memory paddingArguments _
  have hPreparedOriginal : Prepared n N w a u v nodes base hN s.memory final.memory := by
    simpa only [hmArgs,hmSetup] using hPrepared
  have hNodeInput := Prepared.node_input n N w a u v nodes base hN s.memory final.memory hPreparedOriginal hRaw
  refine ⟨tPad+3*level+40,final,?_,?_,hFinalCaches,hPreparedOriginal,hNodeInput,hN,hBound,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · change tPad+3*level+40 ≤ 3*level+40+NLAStructuredInversePaddingProgram.clock n N w
    omega
  · intro x hx
    change x<rawEnd n w a u v nodes output ∨ NLAStructuredInversePaddingProgram.finish n N w v base ≤ x at hx
    have hOutPad : x<base ∨ NLAStructuredInversePaddingProgram.finish n N w v base ≤ x := by omega
    exact (hmPad x hOutPad).trans ((congrFun hmArgs x).trans (congrFun hmSetup x))
  · intro i hi
    calc final.indices i = ready.indices i := hiPad i (by omega)
         _ = setup.indices i := argument_frame paddingArguments (by decide) setup i (by omega)
         _ = s.indices i := hiSetup i hi
  · intro i hi
    calc final.registers i = ready.registers i := hrPad i hi
         _ = setup.registers i := congrFun (run_reals paddingArguments _) i
         _ = s.registers i := congrFun hrSetup i

end NLAStructuredInverseArbitraryPrepared
